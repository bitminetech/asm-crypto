import Proofs.Ed25519PublicKey.X86CallerPointEntry
import Proofs.Ed25519PublicKey.X86PointCoreTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.Poly1305.X86_64 (CodeAuthority callerStack)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.SHA512Block.X86_64 (MachineSeedPath)

def pointCoreFrameBytes : PointOperation → Nat
  | .addition => 632
  | .doubling => 440

def pointCoreArgumentPC : PointOperation → Nat
  | .addition => 353
  | .doubling => 162

structure PointCoreEntryMemory (op : PointOperation) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  text : loaded (pointImage op) base s
  code : CodeAuthority (pointImage op) base auth
  pc : s.rip = base
  live : s.ms = none
  stack : ∀ j < pointCoreFrameBytes op,
    canonical (callerStack s (pointOwnFrame op) + BitVec.ofNat 64 j) = true ∧
      auth.writable (callerStack s (pointOwnFrame op) + BitVec.ofNat 64 j)
  left : ∀ j < 128, canonical (s.regs.get .rsi + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rsi + BitVec.ofNat 64 j)
  right : op = .addition → ∀ j < 128, canonical (s.regs.get .rdx + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rdx + BitVec.ofNat 64 j)

structure PointCoreEntryProof (op : PointOperation) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  entry : PointEntryPlacement op base auth s
  run : PointPath op base auth s (pointOperands op s)
  text : loaded (pointImage op) base (pointOperands op s)
  pc : (pointOperands op s).rip = base + BitVec.ofNat 64 (pointCoreArgumentPC op)
  stack : (pointOperands op s).regs.get .rsp = callerStack s (pointOwnFrame op)
  output : (pointOperands op s).regs.get .rbx = s.regs.get .rdi
  live : (pointOperands op s).ms = none

private theorem wordStack (op : PointOperation) (s : Cpu) :
    callerStack s (pointOwnFrame op) = s.regs.get .rsp - BitVec.ofNat 64 (pointCoreFrameBytes op) := by
  rw [callerStack, BitVec.sub_sub]
  cases op <;> rfl

private theorem pushInCore (sp : Val) (len i j : Nat) (fit : 8 * (i + 1) ≤ len) (small : len < 2^64) :
    sp - BitVec.ofNat 64 (8 * (i + 1)) + BitVec.ofNat 64 j =
    sp - BitVec.ofNat 64 len + BitVec.ofNat 64 (len - 8 * (i + 1) + j) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have delta : BitVec.ofNat 64 len - BitVec.ofNat 64 (8 * (i + 1)) =
      BitVec.ofNat 64 (len - 8 * (i + 1)) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) fit
  rw [← delta, BitVec.sub_eq_add_neg sp, BitVec.sub_eq_add_neg _ (BitVec.ofNat 64 (8 * (i + 1))),
    ← BitVec.add_assoc, BitVec.sub_add_cancel]

private theorem fitCore (op : PointOperation) : 256 ≤ pointCoreFrameBytes op ∧ pointCoreFrameBytes op < 2^64 := by
  cases op <;> decide

private theorem leftByteLength : snapshotLength 0 16 = 142#64 := by decide +kernel
private theorem rightByteLength : snapshotLength 128 16 = 191#64 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pointCoreEntry_fromMemory {op base auth s} (entry : PointCoreEntryMemory op base auth s) :
    PointCoreEntryProof op base auth s := by
  let saved := pointSaved op s
  let setup := pointTarget op s
  let left := pointLeft op s
  let sp := callerStack s (pointOwnFrame op)
  have first := pointSaved_control op s entry.live
  have area := fitCore op
  have grants := callerEnter_granted (auth := auth) (pointOwnFrame op) 7 entry.live (fun i hi p h => by
    obtain ⟨j, fit, eq⟩ := h
    change j < 8 at fit
    subst p
    rw [pushInCore (s.regs.get .rsp) (pointCoreFrameBytes op) i j (by omega) area.2, ← wordStack]
    exact entry.stack _ (by omega))
  have save : PointAccess op base auth s (pointSaveCode op) :=
    fragmentPlacement_fromText (off := 0) (by cases op <;> decide +kernel)
      (by rw [BitVec.add_zero]; exact entry.pc) entry.text entry.code grants first.2.2.2.2.2
  have bytes1 := fragment_keepsText save entry.code entry.text
  have pc1 : saved.rip = base + 17#64 := by rw [show saved.rip = _ from first.1, entry.pc]
  have next := pointTarget_control saved first.2.2.2.2.2
  have move : PointAccess op base auth saved pointTargetCode :=
    fragmentPlacement_fromText (off := 17) (by cases op <;> decide +kernel)
      pc1 bytes1 entry.code ⟨⟨[], rfl, by simp⟩, trivial⟩ next.2.2.2.2.2
  have bytes2 := fragment_keepsText move entry.code bytes1
  have pc2 : setup.rip = base + 20#64 := by rw [show setup.rip = _ from next.1, pc1, BitVec.add_assoc]; rfl
  have stack : setup.regs.get .rsp = sp := next.2.1.trans first.2.1
  have lhs : setup.regs.get .rsi = s.regs.get .rsi := next.2.2.2.1.trans first.2.2.2.1
  have dst : setup.regs.get .rbx = s.regs.get .rdi := next.2.2.1.trans first.2.2.1
  have snap := snapshotWords_admitted setup auth .rsi 0 16 (by decide) next.2.2.2.2.2
    (fun i hi p h => by
      obtain ⟨j, fit, eq⟩ := h
      change j < 8 at fit
      subst p
      rw [lhs, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.left _ (by omega))
    (fun i hi p h => by
      obtain ⟨j, fit, eq⟩ := h
      change j < 8 at fit
      subst p
      rw [stack, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.stack _ (by omega))
  have capture : PointAccess op base auth setup pointSnapshotLeft :=
    fragmentPlacement_fromText (off := 20) (by cases op <;> decide +kernel)
      pc2 bytes2 entry.code snap.1 snap.2.running
  have bytes3 := fragment_keepsText capture entry.code bytes2
  have pc3 : left.rip = base + 162#64 := by
    rw [show left.rip = _ from snap.2.pc, pc2, leftByteLength, BitVec.add_assoc]
    rfl
  have st3 : left.regs.get .rsp = sp := snap.2.stack.trans stack
  have dst3 : left.regs.get .rbx = s.regs.get .rdi := snap.2.destination.trans dst
  have path := (MachineSeedPath.fragment save).trans
    ((MachineSeedPath.fragment move).trans (MachineSeedPath.fragment capture))
  cases op with
  | doubling =>
    exact ⟨⟨save, move, capture, fun h => nomatch h⟩, path, bytes3, pc3, st3, dst3, snap.2.running⟩
  | addition =>
    have rhs : left.regs.get .rdx = s.regs.get .rdx :=
      (snapshotWords_keepsRegister setup .rsi 0 next.2.2.2.2.2 .rdx (by decide) 16).1.trans
        (next.2.2.2.2.1.trans first.2.2.2.2.1)
    have last := snapshotWords_admitted left auth .rdx 128 16 (by decide) snap.2.running
      (fun i hi p h => by
        obtain ⟨j, fit, eq⟩ := h
        change j < 8 at fit
        subst p
        rw [rhs, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact entry.right rfl _ (by omega))
      (fun i hi p h => by
        obtain ⟨j, fit, eq⟩ := h
        change j < 8 at fit
        subst p
        rw [st3, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact entry.stack _ (by change 128 + 8 * i + j < 632; omega))
    have right : PointAccess .addition base auth left pointSnapshotRight :=
      fragmentPlacement_fromText (off := 162) (by decide +kernel) pc3 bytes3 entry.code last.1 last.2.running
    have pc : (pointOperands .addition s).rip = base + 353#64 := by
      rw [show (pointOperands .addition s).rip = _ from last.2.pc, pc3, rightByteLength, BitVec.add_assoc]
      rfl
    exact ⟨⟨save, move, capture, fun _ => right⟩, path.trans (MachineSeedPath.fragment right),
      fragment_keepsText right entry.code bytes3, pc, last.2.stack.trans st3,
      last.2.destination.trans dst3, last.2.running⟩

end Crypto.Ed25519.PublicKey.X86_64
