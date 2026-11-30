# AK(3) の三回帰還と二の冪

[応募原稿](verification/ak3_e3_return/submission_ja.pdf) ・ [編集用 LaTeX](verification/ak3_e3_return/submission_ja.tex)

[ビルド・検算・公理監査の記録](verification/ak3_e3_return/audit/README_ja.md)

## 検証

Lean 4.35.0 と Python 3 を使う。展開したディレクトリで次を実行する。
初回は Lake が固定版の mathlib などを取得するためネットワーク接続が必要になる。

```sh
lake exe cache get
lake build
lake env bash verification/ak3_e3_return/check.sh
```

[2の冪の分類](verification/ak3_e3_return/TerminalPowers.lean) ・ [5,861組の排除](verification/ak3_e3_return/ShortCentral.lean) ・ [有限列挙と証明書の説明](verification/ak3_e3_return/README_ja.md)

[公開の基準版](https://github.com/kushuel-pixel/vesta-lean-verification/tree/bb58423f80d79896a883850958e8381d0e086277)に今回の原稿と下界に関する追加検証を組み合わせた。配布用の Lake 設定では、この検証が使う三つの Verify モジュールをビルド対象とした。

PDF は XeLaTeX で組版した。再組版には Noto Serif CJK JP、Noto Sans CJK JP、Liberation Serif を使う。
