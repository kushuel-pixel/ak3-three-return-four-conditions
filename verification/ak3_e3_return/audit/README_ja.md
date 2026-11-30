# 応募原稿の検証記録

| 原稿の主張 | Lean の宣言 | 確認した内容 |
| --- | --- | --- |
| 定理1 | `SecondMixQuestion.three_iff` | 任意の自由簡約語について、第二語への右乗算ちょうど3回の経路と四条件の同値 |
| 定理2 | `TerminalPowers.terminal_iff` | 任意の整数について、末尾の条件が成り立つことと正の2冪であることの同値 |
| 高さ44への応用 | `ShortCentral.table_sizes`、`ShortCentral.excluded` | 両表の大きさ、指数条件を通る5,861組、表から選んだ中間語対の排除 |
| 巡回簡約長の下界17 | `ShortCentral.length_bound_of_outer_cover` | 両端の短い代表を各表が覆うという二つの仮定から、少なくとも一方の長さが17以上と従う |

両端の網羅性は Python による有限列挙で確認する。原始語への拡張には原稿の文献[2]の定理1を用いる。

## 同梱した実行ログ

- [lake-build.log](lake-build.log) は、配布用プロジェクトの基礎モジュールを `lake build` でビルドしたときの出力。既存ソースに対するインポート・記法などの警告を含み、最終行にビルド成功を記録している。
- [kernel-suite.log](kernel-suite.log) は、原稿の前版で39個の証明モジュールを `lean -DwarningAsError=true` で順に型検査し、続けて3本の Python 検算を実行したときの出力。終了コードは0。これら39モジュール、配布用の基礎モジュール、Python コードおよび証明書データは、前版のZIPと今回のZIPでバイト単位で一致する。
- [axioms.log](axioms.log) は、今回 [SubmissionAudit.lean](SubmissionAudit.lean) を既に型検査したモジュールに対して実行した出力。定理文とともに、証明の公理依存を推移的に表示する。定理1、定理2、下界17で報告された公理は `propext`、`Classical.choice`、`Quot.sound` の3種類。下界に必要な外側の網羅性は定理の引数 `left`、`right` に現れる。

## 再現

配布ZIPのルートで以下を実行する。Lean 4.35.0 と mathlib のバージョンは `lean-toolchain` と `lake-manifest.json` に固定してある。改訂版の `check.sh` は一時ディレクトリに証明を再ビルドし、3本の Python 検算に続けて上記の公理監査も実行する。

```sh
lake exe cache get
lake build
lake env bash verification/ak3_e3_return/check.sh
```
