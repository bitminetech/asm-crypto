import Proofs.Secp256k1Decompress.RISCVRestore

namespace Crypto.Secp256k1.Decompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 550000

open Crypto.RISCV64.Linked (Replay)

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (Op DataGrants scalar dataEvents dataEvents_append data_grants_of_events)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.P256.PointLoad.RISCV64 (observations_public)

theorem epilogue_checked : Crypto.Poly1305.RISCV64.checkFragment DecompressImage.RISCV64.instructions 582 leave = true :=
  by decide +kernel

theorem observations_block (ops : List Op) (u : CPU) :
    blockTrace ops u = Crypto.AES128CTR.RISCV64.observations (ops.map Crypto.AES128CTR.RISCV64.Op.core) u := by
  induction ops generalizing u with
  | nil => rfl
  | cons op tail ih => exact congrArg (List.cons (op.accesses u)) (ih (op.step u))

private theorem reload_events (slots : List FrameSlot) (s : CPU)
    (distinct : ∀ slot ∈ slots, slot.register ≠ 2#5) :
    dataEvents
        (slots.map fun slot => scalar (.load .double slot.register 2 (BitVec.ofNat 64 (160 + 8 * slot.index))) 2) s =
      slots.map (fun slot => .read (s.reg 2 + BitVec.ofNat 64 (160 + 8 * slot.index)) .double) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    let offset := BitVec.ofNat 64 (160 + 8 * slot.index)
    let load := scalar (.load .double slot.register 2 offset) 2
    have keep : (load.step s).reg 2 = s.reg 2 := by
      change ((s.advance 2).put slot.register _).reg 2 = _
      rw [Crypto.RISCV64.reg_put, if_neg (by decide : (2 : Crypto.RISCV64.Reg) ≠ 0)]
      have distinctSlot : (2 : Crypto.RISCV64.Reg) ≠ slot.register := Ne.symm (distinct slot List.mem_cons_self)
      simp only [if_neg distinctSlot, Crypto.RISCV64.reg_advance]
    change Access.read (s.reg 2 + offset) .double :: dataEvents _ (load.step s) = _
    rw [ih _ (fun q member => distinct q (List.mem_cons_of_mem _ member)), keep]
    rfl

theorem epilogue_events (s : CPU) : dataEvents leave s =
    frameSlots.map (fun slot => Access.read (s.reg 2 + BitVec.ofNat 64 (160 + 8 * slot.index)) .double) := by
  have shape : leave = (frameSlots.map fun slot =>
      scalar (.load .double slot.register 2 (BitVec.ofNat 64 (160 + 8 * slot.index))) 2) ++
        [scalar (.addi 2 2 272) 2, scalar .ret 2] := by decide +kernel
  rw [shape, dataEvents_append, reload_events _ _ (by decide +kernel)]
  rfl


theorem return_checked : checkedBlock 582 leave = true := by decide +kernel

theorem Invocation.exit_grants {base : Addr} {s : CPU} (c : Invocation base s) {u : CPU} {tr}
    (path : Replay (imagesAt base) s tr u) (d : Result base s u) : DataGrants leave u := by
  apply data_grants_of_events
  rw [epilogue_events,d.stack]
  intro event member
  obtain ⟨slot,inside,rfl⟩ := List.mem_map.mp member
  have bound : ∀ k ∈ frameSlots, k.index < 13 := by decide +kernel
  have small := bound slot inside
  have addr : (localsArea s).base + BitVec.ofNat 64 (160 + 8 * slot.index) =
      (stackBuffer s).base + BitVec.ofNat 64 (544 + (160 + 8 * slot.index)) := by
    rw [BitVec.ofNat_add 544,← BitVec.add_assoc]
    rfl
  rw [addr]
  exact (retain_read path c.stackRead).window _ (by omega) (by change 544 + (160 + 8 * slot.index) + 8 ≤ 816; omega)

def leaveTrace (u : CPU) := blockTrace leave u

theorem Invocation.exit_path {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {tr}
    (path : Replay (imagesAt base) s tr u) (d : Result base s u) :
    Replay (imagesAt base) u (leaveTrace u) (execute leave u) ∧ Returned s u (execute leave u) := by
  have ret := c.restore d
  exact ⟨c.block path return_checked d.next (c.exit_grants path d),ret⟩

theorem leave_public {base : BitVec 64} {s t : CPU} {u v : CPU} {p q}
    (left : Invocation base s) (right : Invocation base t) (same : SamePublic s t)
    (runA : Replay (imagesAt base) s p u) (runB : Replay (imagesAt base) t q v)
    (x : Result base s u) (y : Result base t v) :
    leaveTrace u = leaveTrace v := by
  have stack := x.stack.trans (same.local_eq.trans y.stack.symm)
  have pc := x.next.trans y.next.symm
  rw [leaveTrace,leaveTrace,observations_block,observations_block]
  apply observations_public epilogue_checked pc
  rw [epilogue_events,epilogue_events,stack]

end Crypto.Secp256k1.Decompress.RISCV64
