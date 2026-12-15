import Proofs.Secp256k1Decompress.X86Store

namespace Crypto.Secp256k1.Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64.Linked (LinkedReplay)
open EthLib.Base.ByteOrder (toBE)

open Crypto.Secp256k1.ModPow.X86_64 (checked_access)

theorem Invocation.stores_granted {base : Val} {a : Authority} {s u : Cpu} (c : Invocation base a s)
    (y : Bool) (p : Positioned base s u (atStore y)) : DataGrants a (storeCode y) u := by
  have src : sourceOff y = 96 ∨ sourceOff y = 128 := by cases y <;> decide
  have dst : destOff y = 0 ∨ destOff y = 32 := by cases y <;> decide
  let len := if y then 8 else 5
  let v := execute (coordinateSource (sourceOff y) len) u
  have load : CoordinateLoaded (sourceOff y) len u v := coordinate_loaded _ _ _ p.live
  unfold storeCode emitCoordinate
  rw [data_grants_append]
  constructor
  · apply coordinate_source_grants _ _ _ p.live
    intro i h
    have sp : u.regs.get .rsp = (stackBuffer s).base + BitVec.ofNat 64 472 := p.stack
    rw [sp,BitVec.add_assoc,← BitVec.ofNat_add]
    exact checked_access (a := a) false c.stackRead.extent c.stackRead.read _ 8 (by change _ ≤ 688; omega)
  · have grant := Crypto.Secp256k1.PublicKey.X86_64.coordinate_output_grants (a := a) v (destOff y)
      (load.live.trans p.live) (by
        intro i h
        rw [load.output,p.destination]
        exact checked_access (a := a) true c.output.extent c.output.write _ 8 (by change _ ≤ 64; omega))
    exact grant

theorem Invocation.write_path {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {tr}
    (path : LinkedReplay (family base) a s tr u) (y : Bool) (p : Positioned base s u (atStore y)) :
    LinkedReplay (family base) a u (storeTrace y u) (store y u) ∧ Stored base s u (store y u) y := by
  have access := c.access .main
  have result := c.stored y p
  exact ⟨fragment_replay (off := atStore y) (ops := storeCode y) (by cases y <;> decide +kernel)
    p.pc (path.keeps_code access (c.code .main)) ⟨access.code,access.separate⟩ (c.stores_granted y p)
    result.pos.live,result⟩

end Crypto.Secp256k1.Decompress.X86_64
