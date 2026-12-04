import Reference.KzgFrCanonical

open Crypto.Kzg.FrCanonical (referenceBytes)
open EthLib.Base.ByteOrder (toLE)

private def vectors : List (Nat × Nat) := [
  (0x0, 0x0),
  (0x1, 0x1bbe869330009d577204078a4f77266aab6fca8f09dc705f13f75b69fe75c040),
  (0x1824b159acc5056f998c4fefecbc4ff55884b7fa0003480200000001fffffffe, 0x1),
  (0x5bc8f5f97cd877d899ad88181ce5880ffb38ec08fffb13fcfffffffd00000003, 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000),
  (0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000, 0x582f20bff99cdff0c135d07dba2ab19aa84dd973f621eb9fec08a495018a3fc1),
  (0x82c819c75dbc4ac544aef1a54b622acc830d59f1a5a25f03099137d3278bfe93, 0x3914a708e5fc22b180d48b47e063102e93e5fb79b97fa2cb9846efcec1bc8510),
  (0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x582f20bff99cdff0c135d07dba2ab19aa84dd973f621eb9fec08a495018a3fc2)]

example : vectors.all (fun (input, result) =>
    referenceBytes (toLE 32 input) == toLE 32 result) = true := by
  decide +kernel
