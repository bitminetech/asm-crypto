import Proofs.Secp256k1Decompress.RISCVStore

namespace Crypto.Secp256k1.Decompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute observations DataGrants dataGrants_append)
open Crypto.RISCV64 (Reg Access)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay)
open EthLib.Base.ByteOrder (toBE)

open Crypto.Secp256k1.PublicKey.RISCV64 (loadCoordinate coordinate_loaded coordinate_as_words)
open Crypto.RISCV64.Linked (fragment_replay checkFragment)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem Invocation.emit_block {base : Addr} {s u : CPU} (c : Invocation base s) {tr off} {ops : List Op}
    (path : Replay (imagesAt base) s tr u)
    (checked : checkFragment (imagesAt 0) .main off ops = true)
    (pc : u.pc = base + BitVec.ofNat 64 off)
    (g : DataGrants ops u) :
    Replay (imagesAt base) u (observations ops u) (execute ops u) := by
  have same (k : Nat) (xs : List Op) :
      checkFragment (imagesAt base) .main k xs = checkFragment (imagesAt 0) .main k xs := by
    induction xs generalizing k with
    | nil => rfl
    | cons a rest ih => simp only [checkFragment,ih]; rfl
  exact fragment_replay (images := imagesAt base) (r := .main) (off := off)
    (by rw [same]; exact checked) pc (path.keeps_code c.code) (path.keeps_exec c.mainExec) g

theorem Invocation.stores_granted {base : Addr} {s u : CPU} (c : Invocation base s) {tr}
    (path : Replay (imagesAt base) s tr u) (y : Bool) (p : Positioned base s u (atStore y)) :
    DataGrants (storeCode y) u := by
  have src : sourceOff y = 96 ∨ sourceOff y = 128 := by cases y <;> decide
  have dst : destOff y = 0 ∨ destOff y = 32 := by cases y <;> decide
  let v := execute (loadCoordinate (BitVec.ofNat 64 (sourceOff y))) u
  have load := coordinate_loaded u (BitVec.ofNat 64 (sourceOff y))
  unfold storeCode emitCoordinate
  rw [dataGrants_append]
  constructor
  · apply coordinate_load_grants
    intro j h
    have sp : u.reg 2#5 = (stackBuffer s).base + BitVec.ofNat 64 544 := p.stack
    rw [sp,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add]
    exact path.keeps_access _ (c.stackRead.window _ (by omega) (by change _ ≤ 816; omega))
  · rw [coordinate_as_words]
    apply emit_grants _ _ _ (by decide +kernel)
    intro j h
    change j < 32 at h
    have pointer : v.reg 18#5 = (outputBuffer s).base := load.output.trans p.destination
    change (Access.write (v.reg 18#5 + BitVec.ofNat 64 (destOff y) + BitVec.ofNat 64 j) .byte).permitted v.mem = true
    have mem : v.mem = u.mem := load.memory
    rw [pointer,mem,BitVec.add_assoc,← BitVec.ofNat_add]
    have rights := retain_write path c.output
    have hit := caller_region_contains_offset _ rights.extent (destOff y + j) (by change _ < 64; omega)
    simpa only [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one,beq_self_eq_true,Bool.true_and]
      using rights.bytes _ hit

theorem Invocation.write_path {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {tr}
    (path : Replay (imagesAt base) s tr u) (y : Bool) (p : Positioned base s u (atStore y)) :
    Replay (imagesAt base) u (storeTrace y u) (store y u) ∧ Stored base s u (store y u) y := by
  exact ⟨c.emit_block path (off := atStore y) (ops := storeCode y) (by cases y <;> decide +kernel)
    p.pc (c.stores_granted path y p),c.stored y p⟩

end Crypto.Secp256k1.Decompress.RISCV64
