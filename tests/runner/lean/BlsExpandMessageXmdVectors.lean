import Reference.BlsXmd
import EthLib.Base.ByteOrder

open Crypto.BlsXmd
open EthLib.Base.ByteOrder (toBE)

-- RFC 9380 SHA-256 expansion computed independently with Python hashlib.
private def data (n : Nat) : ByteArray :=
  ByteArray.mk (((List.range n).map fun i => UInt8.ofNat (37*i + 11)).toArray)

private def check (m d n : Nat) (digest : ByteArray) : IO Unit := do
  let (code, some bytes) := result (data m) (data d) n (4096+m+d) (24+n)
    | throw (IO.userError "unexpected expansion failure")
  unless code == 0 && result (data m) (data d) n (4095+m+d) (24+n) == (1,none) &&
      result (data m) (data d) n (4096+m+d) (23+n) == (1,none) do
    throw (IO.userError "incorrect capacity handling")
  unless bytes.size == n && EthLib.Cryptography.Hash.Sha256.hash bytes == digest do
    throw (IO.userError s!"XMD mismatch for message {m}, tag {d}, length {n}")

#eval do
  check 0 0 0 (ByteArray.mk (toBE 32 0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855).toArray)
  check 0 0 1 (ByteArray.mk (toBE 32 0x949f94d858ef6ad1333164d796a0d777fd82f9155ece7d6fad68c0b992f0e7af).toArray)
  check 1 1 31 (ByteArray.mk (toBE 32 0xd5fc9e830be24ddeb40611f0205a46c8b76015c5bf137d54e1c1de116443d9e5).toArray)
  check 55 255 32 (ByteArray.mk (toBE 32 0xe69f67ed813163c35239decacd7015ac243ebb0e991860edc910d4252b7e29d3).toArray)
  check 56 256 33 (ByteArray.mk (toBE 32 0xe7e2ec9b119f2fd511c0fc56db85e2a295ae96033b79a1954fa9725cff2626f3).toArray)
  check 63 300 64 (ByteArray.mk (toBE 32 0x21f4bd8f81f54315399f6e8d327738e8eaff37b6aac73b12b385d05aeee4a969).toArray)
  check 64 19 65 (ByteArray.mk (toBE 32 0xb7d34993caf6cfa6d43fbeb01cf5140cb5ee6958d2bd3bf93ef98ee4bc0ce4f9).toArray)
  check 88 20 96 (ByteArray.mk (toBE 32 0xf9157fd1c0c07412c6b42d8bd9b1742d274e50e6bb6c55e042a83122320c9345).toArray)
  check 129 32 256 (ByteArray.mk (toBE 32 0xf45eced7258f64e51354f257646d5fc072ad00f72c169c92d3456eb2343a273a).toArray)
  check 5 256 8160 (ByteArray.mk (toBE 32 0x081e26216f227e38d08f495bd197b795391e48ca08d09e0a84443f782d0263b7).toArray)
  for n in [8161,65535,65536,2^64-1] do
    unless result (data 1) (data 2) n 0 0 == (11,none) do
      throw (IO.userError "length error must take priority")
  unless status (2^64-1) 1 1 (2^64-1) 25 == 1 && status (2^64-4096) 0 1 (2^64-1) 25 == 1 do
    throw (IO.userError "scratch overflow accepted")
  IO.println "BLS expand message XMD reference vectors passed"
