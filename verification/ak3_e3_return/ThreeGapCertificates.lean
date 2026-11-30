import ThreeGaps

/-! 三つの指数をもつ中央候補の成立条件を、自由群内の二本の等式で検算する。
各リストの項は関係語またはその逆元の共役を一つ表す。 -/
namespace AK3.E3ReturnQuestion.ThreeGapCertificates

open Verify AtomicSemantics Candidate.AK3AtomicInvariants Candidate.AK3TwoMix
open MiddleQuotients ThreeGaps TwoSidedD

abbrev Factor := F × Bool

private def term (r : F) (u : Factor) : F :=
  u.1 * (if u.2 then r else r⁻¹) * u.1⁻¹

def copies (r : F) (fs : List Factor) : F := (fs.map (term r)).prod

structure Certificate where
  conjugator : F
  factors : List Factor

/-- 指定した向きでの共役を、関係語の共役の積を添えて自由群の等式で証明する。 -/
def Valid (rel target : F) (direction : ℤ) (p : Certificate) : Prop :=
  target = copies rel p.factors * (p.conjugator * r3^direction * p.conjugator⁻¹)

instance (rel target : F) (d : ℤ) (p : Certificate) : Decidable (Valid rel target d p) :=
  inferInstanceAs (Decidable (_ = _))

/-- 因子を選んだ後の検査は、自由群での共役判定一回になる。 -/
theorem residual_iff (r w : F) (d : ℤ) (fs : List Factor) :
    (∃ g, Valid r w d ⟨g,fs⟩) ↔ IsConj (r3^d) ((copies r fs)⁻¹*w) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g,h⟩
    exact ⟨g,by rw [h]; simp⟩
  · rintro ⟨g,h⟩
    refine ⟨g,?_⟩
    change w = copies r fs * (g * r3^d * g⁻¹)
    rw [h]
    simp

private theorem inv_copies (rel : F) (fs : List Factor) :
    ∃ gs, copies rel gs = (copies rel fs)⁻¹ := by
  induction fs with
  | nil => exact ⟨[],by simp [copies]⟩
  | cons u fs ih =>
    obtain ⟨gs,h⟩ := ih
    refine ⟨gs ++ [(u.1,!u.2)],?_⟩
    have flip : term rel (u.1,!u.2) = (term rel u)⁻¹ := by
      rcases u with ⟨c,b⟩
      cases b <;> simp [term,mul_assoc]
    simpa [copies,List.prod_append,flip,mul_inv_rev] using
      congrArg (fun z => z * (term rel u)⁻¹) h

private theorem copies_of_mem (rel w : F) (mem : w ∈ RelatorClosure rel) :
    ∃ fs, copies rel fs = w := by
  refine Subgroup.closure_induction (fun z hz => ?_) ?_ (fun z t _ _ iz it => ?_)
    (fun z _ iz => ?_) mem
  · obtain ⟨a,ha,conj⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    have : a = rel := ha
    subst a
    obtain ⟨c,rfl⟩ := isConj_iff.mp conj
    exact ⟨[(c,true)],by simp [copies,term]⟩
  · exact ⟨[],rfl⟩
  · obtain ⟨fs,rfl⟩ := iz
    obtain ⟨gs,rfl⟩ := it
    exact ⟨fs ++ gs,by simp [copies]⟩
  · obtain ⟨fs,rfl⟩ := iz
    exact inv_copies rel fs

private theorem killed_copies {H : Type*} [Group H] (h : F →* H) {r : F}
    (hr : h r = 1) (fs : List Factor) : h (copies r fs) = 1 := by
  induction fs with
  | nil => simp [copies]
  | cons u fs ih =>
    change h (term r u * copies r fs) = 1
    rcases u with ⟨c,b⟩
    cases b <;> simp [term,hr,ih]

private theorem certificate_iff (r w : F) (d : ℤ) :
    (∃ p, Valid r w d p) ↔
      ∃ c, quotientMap r w = c * (quotientMap r r3)^d * c⁻¹ := by
  let q := quotientMap r
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨q p.conjugator,?_⟩
    change q w = _
    rw [hp,map_mul,killed_copies q (quotientMap_relator r),one_mul]
    simp [q]
  · rintro ⟨c,h⟩
    obtain ⟨g,eq⟩ := QuotientGroup.mk'_surjective (RelatorClosure r) c
    change q g = c at eq
    subst c
    let z := g * r3^d * g⁻¹
    have e : q w = q z := by simpa [z,q] using h
    have mem : w / z ∈ RelatorClosure r := QuotientGroup.eq_iff_div_mem.mp e
    obtain ⟨fs,hfs⟩ := copies_of_mem r _ mem
    exact ⟨⟨g,fs⟩,show w = copies r fs * z by rw [hfs,div_mul_cancel]⟩

private theorem unsigned_iff (r w : F) :
    Modulo r r3 w ↔ (∃ p, Valid r w 1 p) ∨ (∃ p, Valid r w (-1) p) := by
  rw [certificate_iff,certificate_iff]
  simp only [zpow_one,zpow_neg_one]
  exact exists_or

def positives (fs : List Factor) : ℕ := fs.countP fun u => u.2
def negatives (fs : List Factor) : ℕ := fs.countP fun u => !u.2

private theorem count_total (fs : List Factor) : positives fs + negatives fs = fs.length := by
  induction fs with
  | nil => rfl
  | cons u fs ih =>
    rcases u with ⟨g,b⟩
    cases b <;> simp [positives,negatives] at * <;> omega

private def weight (i j : ℤ) : F →* Multiplicative ℤ :=
  FreeGroup.lift fun l => Multiplicative.ofAdd (if l = 0 then i else j)

private def deg (i j : ℤ) (w : F) : ℤ := ((weight i j) w).toAdd

private theorem deg_mul (i j : ℤ) (a b : F) : deg i j (a*b) = deg i j a + deg i j b := by
  simp [deg]
private theorem deg_inv (i j : ℤ) (a : F) : deg i j a⁻¹ = -deg i j a := by simp [deg]
private theorem deg_zpow (i j : ℤ) (a : F) (d : ℤ) : deg i j (a^d) = d * deg i j a := by
  simp [deg]
private theorem deg_conj (i j : ℤ) (a b : F) : deg i j (a*b*a⁻¹) = deg i j b := by
  simp only [deg_mul,deg_inv]; ring
private theorem deg_r (i j : ℤ) : deg i j r3 = -j := by
  simp [deg,r3,X,Y,x,y,weight]
  ring
private theorem deg_u (i j k : ℤ) : deg i j (b5*r3^k) = i-k*j := by
  rw [deg_mul,deg_zpow,deg_r]
  simp [deg,b5,X,Y,x,y,weight]
  ring
private theorem deg_v (i j a b c : ℤ) : deg i j (gapWord a b c) = i+(a+b+c)*j := by
  simp [deg,gapWord,x,y,weight]
  ring

private theorem deg_copies (i j : ℤ) (r : F) (fs : List Factor) :
    deg i j (copies r fs) = ((positives fs : ℤ) - negatives fs) * deg i j r := by
  induction fs with
  | nil => simp [copies,deg,positives,negatives]
  | cons u fs ih =>
    change deg i j (term r u * copies r fs) = _
    rw [deg_mul,ih]
    rcases u with ⟨g,b⟩
    cases b <;> simp [term,deg_conj,deg_inv,positives,negatives] <;> ring

private theorem degree_eq {r w : F} {d : ℤ} {p : Certificate}
    (h : Valid r w d p) (i j : ℤ) :
    deg i j w = ((positives p.factors : ℤ) - negatives p.factors) * deg i j r - d*j := by
  rw [h,deg_mul,deg_copies,deg_conj,deg_zpow,deg_r]
  ring

/-- U を関係語とする等式で、正負の個数差と f の向きは指数で決まる。 -/
theorem left_counts {k a b c d : ℤ} {p : Certificate}
    (h : Valid (b5*r3^k) (gapWord a b c) d p) :
    positives p.factors = negatives p.factors + 1 ∧ d = -(k+a+b+c) := by
  have ex := degree_eq h 1 0
  have ey := degree_eq h 0 1
  simp only [deg_u,deg_v] at ex ey
  simp at ex ey
  have balance : (positives p.factors : ℤ) - negatives p.factors = 1 := by omega
  rw [balance] at ey
  constructor <;> omega

/-- V を関係語とする反対側の等式では、f の向きが逆転する。 -/
theorem right_counts {k a b c d : ℤ} {p : Certificate}
    (h : Valid (gapWord a b c) (b5*r3^k) d p) :
    positives p.factors = negatives p.factors + 1 ∧ d = k+a+b+c := by
  have ex := degree_eq h 1 0
  have ey := degree_eq h 0 1
  simp only [deg_u,deg_v] at ex ey
  simp at ex ey
  have balance : (positives p.factors : ℤ) - negatives p.factors = 1 := by omega
  rw [balance] at ey
  constructor <;> omega

/-- 符号まで指定した自由群の二本の等式が、中央をつなぐための必要十分条件。 -/
theorem positive_iff (k a b c : ℤ) :
    let u := b5*r3^k
    let v := gapWord a b c
    let e := k+a+b+c
    Conditions u v ↔ (4 ∣ b ∨ 3 ∣ c) ∧ (e = 1 ∨ e = -1) ∧
      (∃ p, Valid u v (-e) p) ∧ (∃ q, Valid v u e q) := by
  dsimp only
  constructor
  · intro h
    obtain ⟨pinch,l,r⟩ := (conditions_iff k a b c).mp h
    refine ⟨pinch,exponent_sum h,?_,?_⟩
    · rcases (unsigned_iff _ _).mp l with ⟨p,hp⟩ | ⟨p,hp⟩ <;>
        exact ⟨p,(left_counts hp).2 ▸ hp⟩
    · rcases (unsigned_iff _ _).mp r with ⟨p,hp⟩ | ⟨p,hp⟩ <;>
        exact ⟨p,(right_counts hp).2 ▸ hp⟩
  · rintro ⟨pinch,sign,l,r⟩
    apply (conditions_iff k a b c).mpr
    refine ⟨pinch,(unsigned_iff _ _).mpr ?_,(unsigned_iff _ _).mpr ?_⟩
    · rcases sign with h | h
      · exact Or.inr (by simpa [h] using l)
      · exact Or.inl (by simpa [h] using l)
    · rcases sign with h | h
      · exact Or.inl (h ▸ r)
      · exact Or.inr (h ▸ r)

private theorem separated {a b c : ℤ} (k : ℤ) (pinch : 4 ∣ b ∨ 3 ∣ c) :
    ¬ Modulo r3 (b5*r3^k) (gapWord a b c) := by
  intro h
  have side := (endpoint_iff a b c).mpr pinch
  have first : quotientMap r3 (b5*r3^k) = quotientMap r3 b5 := by simp [quotientMap_relator]
  unfold Modulo at h
  rw [first] at h
  have short : x*y = ak (-1) := by decide +kernel
  have contra := signed_trans h (signed_symm side)
  rw [short] at contra
  exact Candidate.AK3Nonconjugacy.quotient_not_signedConj (-1) contra

private theorem singleton_forces {r w : F} {d : ℤ} {p : Certificate} (h : Valid r w d p)
    (len : p.factors.length = 1) : Modulo r3 r w := by
  obtain ⟨u,hu⟩ := List.length_eq_one_iff.mp len
  rcases u with ⟨g,b⟩
  have eq := congrArg (quotientMap r3) h
  refine ⟨quotientMap r3 g,?_⟩
  cases b
  · right
    simpa [hu,copies,term,quotientMap_relator] using eq
  · left
    simpa [hu,copies,term,quotientMap_relator] using eq

private theorem size_bound {r w : F} {d : ℤ} {p : Certificate} (h : Valid r w d p)
    (sep : ¬ Modulo r3 r w) (balance : positives p.factors = negatives p.factors + 1) :
    1 ≤ negatives p.factors ∧ p.factors.length = 2 * negatives p.factors + 1 := by
  have ns : p.factors.length ≠ 1 := fun hn => sep (singleton_forces h hn)
  have total := count_total p.factors
  omega

/-- 両側とも負のコピーが最低一つあり、合計個数は 3,5,7,... に限られる。 -/
theorem both_sizes {k a b c d e : ℤ} {l r : Certificate} (pinch : 4 ∣ b ∨ 3 ∣ c)
    (hl : Valid (b5*r3^k) (gapWord a b c) d l) (hr : Valid (gapWord a b c) (b5*r3^k) e r) :
    (1 ≤ negatives l.factors ∧ l.factors.length = 2 * negatives l.factors + 1) ∧
    (1 ≤ negatives r.factors ∧ r.factors.length = 2 * negatives r.factors + 1) := by
  have sep := separated (a := a) k pinch
  exact ⟨size_bound hl sep (left_counts hl).1,
    size_bound hr (fun h => sep (signed_symm h)) (right_counts hr).1⟩

/-- 二本の証明書がそろえば、共通の第二語 D を具体的に取れる。 -/
theorem fits_from_certificates (k a b c : ℤ) (l r : Certificate)
    (pinch : 4 ∣ b ∨ 3 ∣ c) (sign : k+a+b+c = 1 ∨ k+a+b+c = -1)
    (hl : Valid (b5*r3^k) (gapWord a b c) (-(k+a+b+c)) l)
    (hr : Valid (gapWord a b c) (b5*r3^k) (k+a+b+c) r) :
    let u := b5*r3^k
    let v := gapWord a b c
    Fits u.toWord (u⁻¹*v).toWord v.toWord := by
  let u := b5*r3^k
  let v := gapWord a b c
  have h : Conditions u v := (positive_iff k a b c).mpr ⟨pinch,sign,⟨l,hl⟩,⟨r,hr⟩⟩
  have hw : Conditions (FreeGroup.mk u.toWord) (FreeGroup.mk v.toWord) := by
    simpa only [FreeGroup.mk_toWord] using h
  simpa only [FreeGroup.mk_toWord] using
    fits_difference (FreeGroup.isReduced_toWord (x := u)) (FreeGroup.isReduced_toWord (x := v)) hw

private theorem difference_certificates (u v : F) (e : ℤ) :
    ((∃ p, Valid u (u⁻¹*v) (-e) p) ∧ (∃ q, Valid v (u⁻¹*v) (-e) q)) ↔
    ((∃ p, Valid u v (-e) p) ∧ (∃ q, Valid v u e q)) := by
  simp only [certificate_iff,map_mul,map_inv,quotientMap_relator,inv_one,one_mul,mul_one]
  apply and_congr_right
  intro _
  constructor <;> rintro ⟨g,h⟩ <;> exact ⟨g,by simpa [mul_assoc] using congrArg Inv.inv h⟩

/-- 正の中央手 U D = V に対し、同じ D を同じ向きの f で二通りに証明する必要十分条件。 -/
theorem common_difference_iff (k a b c : ℤ) :
    let u := b5*r3^k
    let v := gapWord a b c
    let d := u⁻¹*v
    let e := k+a+b+c
    Fits u.toWord d.toWord v.toWord ↔ (4 ∣ b ∨ 3 ∣ c) ∧ (e = 1 ∨ e = -1) ∧
      (∃ p, Valid u d (-e) p) ∧ (∃ q, Valid v d (-e) q) := by
  dsimp only
  rw [difference_certificates]
  constructor
  · intro fit
    have cond := (exists_fit_iff _ _ FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord).mp ⟨_,fit⟩
    exact (positive_iff k a b c).mp (by simpa only [FreeGroup.mk_toWord] using cond)
  · rintro ⟨pinch,sign,⟨l,hl⟩,⟨r,hr⟩⟩
    exact fits_from_certificates k a b c l r pinch sign hl hr

/-- D の補正に使う共役は正負同数。入口条件を通るとき、各側に少なくとも一組が要る。 -/
theorem difference_pairs {k a b c d : ℤ} {rel : F} {p : Certificate} (pinch : 4 ∣ b ∨ 3 ∣ c)
    (side : rel = b5*r3^k ∨ rel = gapWord a b c)
    (valid : Valid rel ((b5*r3^k)⁻¹*gapWord a b c) d p) :
    positives p.factors = negatives p.factors ∧ 1 ≤ negatives p.factors := by
  have hr : deg 1 0 rel = 1 := by rcases side with h | h <;> simp [h,deg_u,deg_v]
  have hu : deg 1 0 (b5*r3^k) = 1 := by simp [deg_u]
  have hv : deg 1 0 (gapWord a b c) = 1 := by simp [deg_v]
  have hd : deg 1 0 ((b5*r3^k)⁻¹*gapWord a b c) = 0 := by rw [deg_mul,deg_inv,hu,hv]; rfl
  have ex := degree_eq valid 1 0
  rw [hd,hr] at ex
  have balance : positives p.factors = negatives p.factors := by omega
  have nonempty : p.factors ≠ [] := by
    intro empty
    have eq := congrArg (quotientMap r3) valid
    simp [empty,copies,quotientMap_relator] at eq
    apply separated (a := a) k pinch
    exact ⟨1,Or.inl (by simpa [quotientMap_relator] using (inv_mul_eq_one.mp eq).symm)⟩
  have len := List.length_pos_iff.mpr nonempty
  have total := count_total p.factors
  exact ⟨balance,by omega⟩

private abbrev qf := quotientMap r3

private theorem same_x_degree {u v : F} (h : qf u = qf v) : deg 1 0 u = deg 1 0 v := by
  obtain ⟨fs,eq⟩ := copies_of_mem r3 (u/v) (QuotientGroup.eq_iff_div_mem.mp h)
  have e := congrArg (deg 1 0) eq
  rw [deg_copies,deg_r,div_eq_mul_inv,deg_mul,deg_inv] at e
  omega

private theorem projected_min {r w : F} {fs : List Factor}
    (hr : deg 1 0 r = 1) (hw : deg 1 0 w = 1) (sep : ¬ Modulo r3 r w)
    (eq : qf w = qf (copies r fs)) : 3 ≤ fs.length := by
  have balance := same_x_degree eq
  rw [deg_copies,hr,hw,mul_one] at balance
  have single : fs.length ≠ 1 := by
    intro len
    obtain ⟨⟨g,b⟩,rfl⟩ := List.length_eq_one_iff.mp len
    apply sep
    refine ⟨qf g,?_⟩
    cases b
    · right; simpa [copies,term] using eq
    · left; simpa [copies,term] using eq
  have total := count_total fs
  omega

/-- f=1 での両方向の分解に対しても、三項未満は不可能。 -/
theorem projected_minimum (k a b c : ℤ) (pinch : 4 ∣ b ∨ 3 ∣ c) :
    let u := b5*r3^k
    let v := gapWord a b c
    (∀ fs, qf v = qf (copies u fs) → 3 ≤ fs.length) ∧
    (∀ fs, qf u = qf (copies v fs) → 3 ≤ fs.length) := by
  have hu : deg 1 0 (b5*r3^k) = 1 := by simp [deg_u]
  have hv : deg 1 0 (gapWord a b c) = 1 := by simp [deg_v]
  have sep := separated (a := a) k pinch
  exact ⟨fun _ => projected_min hu hv sep,
    fun _ => projected_min hv hu (fun h => sep (signed_symm h))⟩

private theorem projected_conjugator {a b c : ℤ} (pinch : 4 ∣ b ∨ 3 ∣ c) :
    ∃ g : F, qf x = qf g * qf (gapWord a b c) * (qf g)⁻¹ := by
  let v := gapWord a b c
  have side : Modulo r3 (x*y) v := (endpoint_iff a b c).mpr pinch
  obtain ⟨z,eq⟩ := signed_symm side
  obtain ⟨w,hw⟩ := QuotientGroup.mk'_surjective (RelatorClosure r3) z
  change qf w = z at hw
  subst z
  rcases eq with pos | neg
  · have shift0 : (qf y)^(-3:ℤ) * qf (x*y) * ((qf y)^(-3:ℤ))⁻¹ = qf x := by
      simpa using shift (-1)
    refine ⟨y^(-3:ℤ)*w,?_⟩
    change qf (x*y) = qf w * qf v * (qf w)⁻¹ at pos
    rw [← shift0,pos,map_mul,map_zpow]
    dsimp [v]
    group
  · have e : qf (x*y) = qf (w*v⁻¹*w⁻¹) := by simpa only [map_mul,map_inv] using neg
    have bad := same_x_degree e
    rw [deg_conj,deg_inv,show deg 1 0 v = 1 by simp [v,deg_v]] at bad
    have exy : deg 1 0 (x*y) = 1 := by decide +kernel
    omega

/-- f=1 まで射影した片側の三項分解は、入口条件を通る全ての V で作れる。 -/
theorem projected_three (k a b c : ℤ) (pinch : 4 ∣ b ∨ 3 ∣ c) :
    ∃ fs : List Factor, positives fs = 2 ∧ negatives fs = 1 ∧
      qf (b5*r3^k) = qf (copies (gapWord a b c) fs) := by
  obtain ⟨g,hg⟩ := projected_conjugator (a := a) pinch
  let v := gapWord a b c
  let l := y^(-5:ℤ)
  refine ⟨[(g,true),(g,true),(l*g,false)],rfl,rfl,?_⟩
  have pos : qf (term v (g,true)) = qf x := by
    change qf (g*v*g⁻¹) = _
    simpa only [map_mul,map_inv] using hg.symm
  have neg : qf (term v (l*g,false)) = qf l * (qf x)⁻¹ * (qf l)⁻¹ := by
    change qf (l*g*v⁻¹*(l*g)⁻¹) = _
    rw [hg]
    simp only [map_mul,map_inv,v]
    group
  have eb : b5 = x * (x * (l*x⁻¹*l⁻¹)) := by
    simp only [b5,X,Y,l,pow_two]
    group
  change qf (b5*r3^k) = qf (term v (g,true) * (term v (g,true) * (term v (l*g,false)*1)))
  rw [map_mul, map_zpow,quotientMap_relator,one_zpow,mul_one,map_mul,pos,map_mul,pos,mul_one,neg,eb]
  simp only [map_mul,map_inv]

private def seed : List Factor := [(1,true),(x⁻¹,false),(y^3*x⁻¹,true)]

/-- s の正・負・正の三項を f=1 に写すと、積は (xy⁹) x (xy⁹)⁻¹ になる。 -/
theorem projected_forward_seed :
    qf (copies b5 seed) = qf (x*y^9) * qf x * (qf (x*y^9))⁻¹ := by
  let A := qf x
  let B := qf y
  let t := A * B^(-5:ℤ) * A⁻¹ * B^5 * A
  have rel : A⁻¹ * B^3 * A = B^4 := by simpa [A,B] using transport 1
  have back : A * B^4 * A⁻¹ = B^3 := by rw [← rel]; group
  have rel_t : t⁻¹ * B^3 * t = B^4 := by
    calc
      _ = A⁻¹ * B^(-5:ℤ) * A * (B^5 * (A⁻¹ * B^3 * A) * B^(-5:ℤ)) *
          A⁻¹ * B^5 * A := by dsimp [t]; group
      _ = A⁻¹ * B^(-5:ℤ) * (A * B^4 * A⁻¹) * B^5 * A := by rw [rel]; group
      _ = A⁻¹ * B^3 * A := by rw [back]; group
      _ = B^4 := rel
  have t_eq : A⁻¹ * qf b5 * A = t := by
    dsimp [A,B,t,b5,X,Y]
    simp only [map_mul,map_pow,map_inv,pow_two]
    group
  have prod : qf (copies b5 seed) = qf b5 * B := by
    calc
      _ = qf b5 * ((A⁻¹ * qf b5 * A)⁻¹ * B^3 * (A⁻¹ * qf b5 * A)) * (B^3)⁻¹ := by
        simp [seed,copies,term,map_mul,A,B,mul_assoc]
      _ = _ := by rw [t_eq,rel_t]; group
  have rel2 : A⁻¹ * B^6 * A = B^8 := by simpa [A,B] using transport 2
  have rel3 : A⁻¹ * B^9 * A = B^12 := by simpa [A,B] using transport 3
  have shift3 : B^9 * A * (B^9)⁻¹ = A * B^3 := by
    calc
      _ = A * (A⁻¹ * B^9 * A) * (B^9)⁻¹ := by group
      _ = _ := by rw [rel3]; group
  calc
    _ = qf b5 * B := prod
    _ = A * (A * B^(-5:ℤ) * (A⁻¹ * B^6 * A)) * A⁻¹ := by
      dsimp [A,B,b5,X,Y]
      simp only [map_mul,map_pow,map_inv,pow_two]
      group
    _ = A * (A * B^3) * A⁻¹ := by rw [rel2]; group
    _ = _ := by rw [← shift3]; simp [A,B,mul_assoc]

private theorem conjugate_copies (r g : F) (fs : List Factor) :
    copies r (fs.map fun f => (g*f.1,f.2)) = g * copies r fs * g⁻¹ := by
  induction fs with
  | nil => simp [copies]
  | cons u fs ih =>
    rcases u with ⟨c,b⟩
    change term r (g*c,b) * copies r _ = g * (term r (c,b) * copies r fs) * g⁻¹
    rw [ih]
    cases b <;> simp [term,mul_assoc]

private theorem copies_same_image {u v : F} (eq : qf u = qf v) (fs : List Factor) :
    qf (copies u fs) = qf (copies v fs) := by
  induction fs with
  | nil => rfl
  | cons p fs ih =>
    rcases p with ⟨c,b⟩
    change qf (term u (c,b) * copies u fs) = qf (term v (c,b) * copies v fs)
    cases b <;> simp [term,eq,ih]

/-- 同じ全ての候補で、f=1 に写した逆向きの三項分解も実現する。 -/
theorem projected_three_forward (k a b c : ℤ) (pinch : 4 ∣ b ∨ 3 ∣ c) :
    ∃ fs : List Factor, positives fs = 2 ∧ negatives fs = 1 ∧
      qf (gapWord a b c) = qf (copies (b5*r3^k) fs) := by
  obtain ⟨g,hg⟩ := projected_conjugator (a := a) pinch
  let m := x*y^9*g
  refine ⟨seed.map (fun p => (m⁻¹*p.1,p.2)),rfl,rfl,?_⟩
  have eu : qf (b5*r3^k) = qf b5 := by simp [quotientMap_relator]
  rw [conjugate_copies,map_mul,map_mul,map_inv,inv_inv,copies_same_image eu,projected_forward_seed,hg]
  simp [m,map_mul,mul_assoc]

end AK3.E3ReturnQuestion.ThreeGapCertificates
