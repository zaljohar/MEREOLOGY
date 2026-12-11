# Independent replay of the syntactic theorem

`SourceChallenge.lean` supplies the fixed statement to Comparator. `SourceSolution.lean` supplies the proof of that statement. `SourceNegative.lean` adds a conjunct to the source premise and must trigger Comparator's statement-mismatch result.

`export-sha256.txt` identifies the three transitive exports. The five locks accepted the solution export. The positive and negative Comparator logs, each checker log, and their exit codes are recorded beside the fixtures. The original export files are under `/workspace/work/source-completeness`.
