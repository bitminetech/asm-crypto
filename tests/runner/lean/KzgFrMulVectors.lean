import Reference.KzgFrMul

open Crypto.Kzg.FrMul (referenceBytes)
open EthLib.Base.ByteOrder (toLE)

private def vectors : List (Nat × Nat × Nat) := [
  (0x0, 0x0, 0x0),
  (0x0, 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000, 0x0),
  (0x1, 0x1, 0x1bbe869330009d577204078a4f77266aab6fca8f09dc705f13f75b69fe75c040),
  (0x1, 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000, 0x582f20bff99cdff0c135d07dba2ab19aa84dd973f621eb9fec08a495018a3fc1),
  (0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000, 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000, 0x1bbe869330009d577204078a4f77266aab6fca8f09dc705f13f75b69fe75c040),
  (0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000, 0x1bbe869330009d577204078a4f77266aab6fca8f09dc705f13f75b69fe75c03f),
  (0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x1, 0x582f20bff99cdff0c135d07dba2ab19aa84dd973f621eb9fec08a495018a3fc2),
  (0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x0, 0x0),
  (0x1824b159acc5056f998c4fefecbc4ff55884b7fa0003480200000001fffffffe, 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000, 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000),
  (0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001, 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000, 0x0),
  (0xc9d2e74cd3f20a56dd59afc4a30d0d1cbc54ac214bbe701f600205c4475c4549, 0x2ed6f64b23a72905be8f3a14ed5b3675763437cf49380fa8544aa75a8ef03ccf, 0x2688659507cf1c728a605903daffadf559060a8e8d2b56c8b0d87cbff3d8fff5)]

example : vectors.all (fun (a, b, result) =>
    referenceBytes (toLE 32 a) (toLE 32 b) == toLE 32 result) = true := by
  decide +kernel
