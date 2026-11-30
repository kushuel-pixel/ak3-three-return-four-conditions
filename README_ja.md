# AK(3) の三回帰還と二の冪

[English edition](README.md) · [英語版 PDF](verification/ak3_e3_return/submission_en.pdf)

**四つの商条件による帰還の特徴づけと末尾指数の分類**

[提出用 PDF（日本語・A4 2ページ）](verification/ak3_e3_return/submission_ja.pdf) · [編集用 LaTeX](verification/ak3_e3_return/submission_ja.tex) · [提出版 rev2 の PDF・ソース ZIP をダウンロード](https://github.com/kushuel-pixel/ak3-three-return-four-conditions/releases/tag/rev2)

## 原稿と証明の対応

| 原稿 | 結果 | 証明・検算 |
| --- | --- | --- |
| 定理1（p. 1） | 任意の自由簡約語 $w$ について、$(w,b_4)$ から $E_3$ へ第二語への右乗算をちょうど3回使って帰還できることは、二つの中間語 $u,v$ が四つの商条件を同時に満たすことと同値。 | [`SecondMixQuestion.three_iff`](verification/ak3_e3_return/SecondMixQuestion.lean#L87) |
| 定理2（pp. 1–2） | $v=x^n y$ が末尾の条件を満たす整数 $n$ は $1,2,4,8,\ldots$ で尽くされる。 | [`TerminalPowers.terminal_iff`](verification/ak3_e3_return/TerminalPowers.lean#L202) |
| 高さ44の72組への応用（p. 2） | 四条件を満たす中間語があれば、少なくとも一方の巡回簡約長は17以上。 | [有限列挙](verification/ak3_e3_return/check_intermediates.py) · [5,861組の排除と下界](verification/ak3_e3_return/ShortCentral.lean#L144) |

下界17には二つの網羅性仮定がある。長さ16以下の候補が両端の表（64語と363語）で尽くされることを Python で検算し、表から得る5,861組の排除を Lean で証明した。この72組からの三回帰還の存在、長さ17での下界の達成、元の $S$ から $E_3$ への到達は未解決である。[列挙と証明書の詳細](verification/ak3_e3_return/README_ja.md)

## 検証を再現する

Lean 4.35.0（elan / Lake）、Python 3、Bash を使う。リポジトリのルート、または提出用 ZIP を展開したディレクトリで実行する。初回は固定版の mathlib などを取得するためネットワーク接続が必要になる。

```sh
lake exe cache get
lake build
lake env bash verification/ak3_e3_return/check.sh
```

最後のコマンドは Lean の39モジュールを型検査し、Python の検算3件と公理監査を実行する。定理1・定理2の公理依存は `propext`、`Classical.choice`、`Quot.sound`。下界の定理文では二つの網羅性仮定を引数 `left`、`right` として確認できる。[実行ログの来歴](verification/ak3_e3_return/audit/README_ja.md) · [定理文と公理依存の出力](verification/ak3_e3_return/audit/axioms.log)

PDF は XeLaTeX で組版した。再組版には Noto Serif CJK JP、Noto Sans CJK JP、Liberation Serif を使う。

## 提出版の来歴

この提出版は、[検証プロジェクトの基準コミット](https://github.com/kushuel-pixel/vesta-lean-verification/tree/bb58423f80d79896a883850958e8381d0e086277)に原稿と下界の追加検証を合わせたもの。配布用の Lake 設定では、この検証が使う三つの Verify モジュールをビルド対象とした。

[rev2 リリース](https://github.com/kushuel-pixel/ak3-three-return-four-conditions/releases/tag/rev2)には提出時の PDF と ZIP を収録した。ZIP の展開時点の全87ファイルは[初期コミット](https://github.com/kushuel-pixel/ak3-three-return-four-conditions/tree/8b40d60fa7334a01787dbe54e8bcc6900757832e)でも参照できる。

| 提出ファイル | SHA-256 |
| --- | --- |
| `AK3_THREE_RETURN_FOUR_CONDITIONS_rev2_ja.pdf` | `0db4cbcdd41364d71d215831b9fee7e7e1ce4ac0ebc17c82cea8ded9a3449f51` |
| `AK3_THREE_RETURN_FOUR_CONDITIONS_rev2_source.zip` | `b4ab1ae5e60cfbf190233b221da70ecb1aecf034bb245be6672d730415d87104` |
