import Proofs.Ed25519PublicKey.X86CallerPointFieldFrame

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation DataArg)
open Crypto.Poly1305.X86_64 (callerStack caller_enter_execution enteredCaller entered_caller_state)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase frame_saved_outside frame_saved_memory enteredFrame)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def pointLinkByte (s : Cpu) (j : Fin 8) : Val :=
  s.regs.get .rsp + BitVec.ofNat 64 j.val

private theorem coreLinkSlot (op : PointOperation) (s : Cpu) (j : Fin 8) :
    pointLinkByte s j = callerStack s (pointOwnFrame op) +
      BitVec.ofNat 64 (pointCoreFrameBytes op + j.val) := by
  unfold pointLinkByte callerStack
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have adjust : 48#64 + pointOwnFrame op = BitVec.ofNat 64 (pointCoreFrameBytes op) := by cases op <;> rfl
  rw [BitVec.sub_sub, adjust, BitVec.sub_add_cancel]

private theorem bytesFromStack (sp : Val) (a b : Nat) :
    sp + BitVec.ofNat 64 a - (sp + BitVec.ofNat 64 b) =
      BitVec.ofNat 64 a - BitVec.ofNat 64 b := by
  have c : sp + BitVec.ofNat 64 a =
      (BitVec.ofNat 64 a - BitVec.ofNat 64 b) + (sp + BitVec.ofNat 64 b) := by
    calc
      sp + BitVec.ofNat 64 a = sp + ((BitVec.ofNat 64 a - BitVec.ofNat 64 b) + BitVec.ofNat 64 b) := by
        rw [BitVec.sub_add_cancel]
      _ = _ := by ac_rfl
  rw [c, BitVec.add_sub_cancel]

theorem slotGap (sp : Val) (a b : Nat) (aSmall : a < 1024) (bSmall : b < 1024)
    (count : Nat) (countSmall : count ≤ 64) (apart : a < b ∨ b + count ≤ a) :
    count ≤ (sp + BitVec.ofNat 64 a - (sp + BitVec.ofNat 64 b)).toNat := by
  rw [bytesFromStack, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2^64), Nat.mod_eq_of_lt (by omega : b < 2^64)]
  rcases apart with before | after
  · have modEq : (2^64 - b + a) % 2^64 = 2^64 - b + a := Nat.mod_eq_of_lt (by omega)
    rw [modEq]
    omega
  · have eq : 2^64 - b + a = (a - b) + 2^64 := by omega
    rw [eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem snapshotLinkGap (op : PointOperation) (s t : Cpu) (j : Fin 8)
    (stack : t.regs.get .rsp = callerStack s (pointOwnFrame op)) (start i : Nat)
    (fit : start + 8 * i + 8 ≤ 256) :
    8 ≤ (pointLinkByte s j - (t.regs.get .rsp + BitVec.ofNat 64 (start + 8 * i))).toNat := by
  rw [coreLinkSlot op s j, stack]
  have hj := j.isLt
  cases op
  · exact slotGap _ (632 + j.val) (start + 8 * i) (by omega) (by omega) 8 (by decide)
      (Or.inr (by omega))
  · exact slotGap _ (440 + j.val) (start + 8 * i) (by omega) (by omega) 8 (by decide)
      (Or.inr (by omega))

private theorem pointSaved_keepsLink (op : PointOperation) (s : Cpu) (live : s.ms = none) (j : Fin 8) :
    (pointSaved op s).mem.read (pointLinkByte s j) = s.mem.read (pointLinkByte s j) := by
  have saved : (pointSaved op s).mem = pushedMemory s 6 := by
    rw [show pointSaved op s = enteredCaller s (pointOwnFrame op) 7 from
      caller_enter_execution s (pointOwnFrame op) 7 live]
    exact (entered_caller_state s (pointOwnFrame op) 7).2.2.2
  have gap : 48 ≤ (pointLinkByte s j - savedBase s).toNat := by
    have hj := j.isLt
    have offset : pointLinkByte s j = savedBase s + BitVec.ofNat 64 (48 + j.val) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, savedBase, BitVec.sub_add_cancel]
      rfl
    rw [offset]
    have h := slotGap (savedBase s) (48 + j.val) 0 (by omega) (by decide) 48 (by decide) (Or.inr (by omega))
    simpa using h
  rw [saved, ← frame_saved_memory .entry s]
  exact frame_saved_outside .entry s _ gap

private theorem pointTarget_keepsMemory (s : Cpu) (live : s.ms = none) :
    (run pointTargetCode s).mem = s.mem := by
  have eq := Crypto.Poly1305.X86_64.move_effect s .rbx .rdi live
  change (step (Crypto.Poly1305.X86_64.move .rbx .rdi) s).mem = s.mem
  rw [eq]

private theorem pointLeft_keepsLink (op : PointOperation) (s : Cpu) (live : s.ms = none) (j : Fin 8) :
    (byteView (pointLeft op s).mem).cells (pointLinkByte s j) = (byteView s.mem).cells (pointLinkByte s j) := by
  have frame := pointSaved_control op s live
  have target := pointTarget_control (pointSaved op s) frame.2.2.2.2.2
  have stack := target.2.1.trans frame.2.1
  have prev := snapshotWords_frame (pointTarget op s) .rsi 0 16 target.2.2.2.2.2 (pointLinkByte s j)
    (fun i fit => snapshotLinkGap op s (pointTarget op s) j stack 0 i (by omega))
  have select : (pointTarget op s).mem = (pointSaved op s).mem := pointTarget_keepsMemory _ frame.2.2.2.2.2
  change (byteView (pointLeft op s).mem).cells _ = _
  exact prev.trans (by
    rw [select]
    simp only [byteView, Arm64.Memory.ofFn]
    rw [pointSaved_keepsLink op s live j])

set_option maxRecDepth 8192 in
theorem pointOperands_keepsLink (op : PointOperation) (s : Cpu) (live : s.ms = none) (j : Fin 8) :
    (byteView (pointOperands op s).mem).cells (pointLinkByte s j) = (byteView s.mem).cells (pointLinkByte s j) := by
  cases op
  · have frame := pointSaved_control .addition s live
    have target := pointTarget_control (pointSaved .addition s) frame.2.2.2.2.2
    have control := snapshotWords_keepsRegister (pointTarget .addition s) .rsi 0 target.2.2.2.2.2
      .rsp (by decide) 16
    have stack := control.1.trans (target.2.1.trans frame.2.1)
    have snap := snapshotWords_frame (pointLeft .addition s) .rdx 128 16 control.2 (pointLinkByte s j)
      (fun i fit => snapshotLinkGap .addition s (pointLeft .addition s) j stack 128 i (by omega))
    exact snap.trans (pointLeft_keepsLink .addition s live j)
  · exact pointLeft_keepsLink .doubling s live j

private theorem savedCellAboveSnapshots (op : PointOperation) (s t : Cpu) (j : Fin 56)
    (stack : t.regs.get .rsp = callerStack s (pointOwnFrame op)) (dst i : Nat)
    (fit : dst + 8 * i + 8 ≤ 256) :
    8 ≤ (savedBase s + BitVec.ofNat 64 j.val - (t.regs.get .rsp + BitVec.ofNat 64 (dst + 8 * i))).toNat := by
  have base : savedBase s = callerStack s (pointOwnFrame op) + pointOwnFrame op := by
    rw [callerStack, savedBase, BitVec.sub_add_cancel]
  rw [base, ← stack, BitVec.add_assoc]
  have hj := j.isLt
  cases op
  · change 8 ≤ (t.regs.get .rsp + (BitVec.ofNat 64 584 + BitVec.ofNat 64 j.val) -
      (t.regs.get .rsp + BitVec.ofNat 64 (dst + 8 * i))).toNat
    rw [← BitVec.ofNat_add]
    exact slotGap _ (584 + j.val) (dst + 8 * i) (by omega) (by omega) 8 (by decide) (Or.inr (by omega))
  · change 8 ≤ (t.regs.get .rsp + (BitVec.ofNat 64 392 + BitVec.ofNat 64 j.val) -
      (t.regs.get .rsp + BitVec.ofNat 64 (dst + 8 * i))).toNat
    rw [← BitVec.ofNat_add]
    exact slotGap _ (392 + j.val) (dst + 8 * i) (by omega) (by omega) 8 (by decide) (Or.inr (by omega))

set_option maxRecDepth 8192 in
theorem pointOperands_keepsSaved (op : PointOperation) (s : Cpu) (live : s.ms = none) (j : Fin 56) :
    let p := savedBase s + BitVec.ofNat 64 j.val
    (byteView (pointOperands op s).mem).cells p = (byteView (pointSaved op s).mem).cells p := by
  let p := savedBase s + BitVec.ofNat 64 j.val
  have frame := pointSaved_control op s live
  have target := pointTarget_control (pointSaved op s) frame.2.2.2.2.2
  have stack := target.2.1.trans frame.2.1
  have after := snapshotWords_frame (pointTarget op s) .rsi 0 16 target.2.2.2.2.2 p
    (fun i fit => savedCellAboveSnapshots op s (pointTarget op s) j stack 0 i (by omega))
  have targetMemory : (pointTarget op s).mem = (pointSaved op s).mem :=
    pointTarget_keepsMemory _ frame.2.2.2.2.2
  have left : (byteView (pointLeft op s).mem).cells p = (byteView (pointSaved op s).mem).cells p :=
    after.trans (congrArg (fun mem => (byteView mem).cells p) targetMemory)
  cases op
  · have checked := snapshotWords_keepsRegister (pointTarget .addition s) .rsi 0 target.2.2.2.2.2 .rsp (by decide) 16
    have leftStack : (pointLeft .addition s).regs.get .rsp = callerStack s (pointOwnFrame .addition) :=
      checked.1.trans stack
    have right := snapshotWords_frame (pointLeft .addition s) .rdx 128 16 checked.2 p
      (fun i fit => savedCellAboveSnapshots .addition s (pointLeft .addition s) j leftStack 128 i (by omega))
    exact right.trans left
  · exact left

end Crypto.Ed25519.PublicKey.X86_64
