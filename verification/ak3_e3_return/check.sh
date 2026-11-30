#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")"
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
export LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}"

modules=(
  E3ReturnQuestion Cyclic13Landing ThreeFirstMix TwoSidedD MiddleQuotients
  PrimitiveSlice PowerFamilies ThreeGaps ThreeGapCertificates ThreeGapTen
  ThreeGapShort ThreeGapEven ThreeGapOdd ThreeGapTwelve ThreeGapThirteen
  UnrestrictedPaths FiniteImagesOfF SurvivingPivots PivotLifts
  AbelianKernelLifts ConjugatorLabels OrderWitness NilpotentKernelLifts
  LowerCentralSeparation UniformRouteQuestion EdgeObservations ShortEndpoint
  FirstCollision EndpointEnumeration FirstConjugacy SecondMix SecondMixQuestion TerminalPowers
  FirstPrimitive SquareSearch SquareUniform SquareResidue IntermediateBounds ShortCentral
)
for module in "${modules[@]}"; do
  printf 'Checking %s\n' "$module"
  lean -DwarningAsError=true -o "$build_dir/$module.olean" "$PWD/$module.lean"
done

python3 verify.py
python3 check_three_short.py
python3 check_first_conjugacy.py

lean -DwarningAsError=true "$PWD/audit/SubmissionAudit.lean"
