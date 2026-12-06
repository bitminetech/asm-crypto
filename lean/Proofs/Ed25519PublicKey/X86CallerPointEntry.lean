import Proofs.Ed25519PublicKey.X86CallerPointDispatch
import Proofs.Ed25519PublicKey.X86PointMulEntryTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority callerStack)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.SHA512Block.X86_64 (MachineSeedPath)

structure PointMulEntryMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  text : loaded pointMulImage base s
  code : CodeAuthority pointMulImage base auth
  pc : s.rip = base
  live : s.ms = none
  writes : ∀ j < 440, canonical (callerStack s 392#64 + BitVec.ofNat 64 j) = true ∧
    auth.writable (callerStack s 392#64 + BitVec.ofNat 64 j)
  table : ∀ j < 128, canonical (s.regs.get .rdx + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rdx + BitVec.ofNat 64 j)

structure PointMulEntryProof (base : Val) (auth : Authority) (s : Cpu) : Prop where
  save : PointMulAccess base auth s mulSave
  pointers : PointMulAccess base auth (mulSaved s) mulPointers
  snapshot : PointMulAccess base auth (mulPointerReady s) mulBaseSnapshot
  neutral : PointMulAccess base auth (mulBaseSaved s) neutralCode
  index : PointMulAccess base auth (mulNeutral s) mulIndexCode
  path : MachineSeedPath pointDecode pointMulImage base auth s (mulEntered s)
  pc : (mulEntered s).rip = base + 363#64
  stack : (mulEntered s).regs.get .rsp = callerStack s 392#64
  live : (mulEntered s).ms = none
  counter : (mulEntered s).regs.get .r12 = 255#64

private theorem pushOffset (sp : Val) (i j : Nat) (fit : i < 6) :
    sp - BitVec.ofNat 64 (8 * (i + 1)) + BitVec.ofNat 64 j =
    sp - 48#64 - 392#64 + BitVec.ofNat 64 (440 - 8 * (i + 1) + j) := by
  rw [BitVec.sub_sub, ← show BitVec.ofNat 64 440 = 48#64 + 392#64 from rfl,
    BitVec.ofNat_add, ← BitVec.add_assoc]
  have delta : BitVec.ofNat 64 440 - BitVec.ofNat 64 (8 * (i + 1)) =
      BitVec.ofNat 64 (440 - 8 * (i + 1)) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)
  rw [← delta, BitVec.sub_eq_add_neg sp, BitVec.sub_eq_add_neg _ (BitVec.ofNat 64 (8 * (i + 1))),
    ← BitVec.add_assoc, BitVec.sub_add_cancel]

private theorem indexCursor (s : Cpu) (live : s.ms = none) :
    (run mulIndexCode s).rip = s.rip + 6#64 ∧ (run mulIndexCode s).ms = none := by
  change let u := step ⟨.mov .d (.reg .r12) (.imm 255#64), 6⟩ s
    u.rip = _ ∧ u.ms = _
  rw [step_mov_reg_imm _ _ _ live]
  exact ⟨rfl, live⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem pointMulEntry_fromMemory {base auth s} (entry : PointMulEntryMemory base auth s) :
    PointMulEntryProof base auth s := by
  let ready := mulSaved s
  let copied := mulPointerReady s
  let selected := mulBaseSaved s
  let init := mulNeutral s
  have layout := mulSavedControl s entry.live
  have save : PointMulAccess base auth s mulSave := by
    have grant := callerEnter_granted (auth := auth) 392#64 7 entry.live (fun i n p inside => by
      obtain ⟨j, fit, eq⟩ := inside
      change j < 8 at fit
      subst p
      rw [pushOffset (s.regs.get .rsp) i j n]
      exact entry.writes _ (by omega))
    exact fragmentPlacement_fromText (off := 0) (by decide +kernel)
      (by rw [BitVec.add_zero]; exact entry.pc) entry.text entry.code grant layout.2.2.2.2
  have text0 := fragment_keepsText save entry.code entry.text
  have cursor : ready.rip = base + 17#64 := by rw [show ready.rip = _ from layout.1, entry.pc]
  have ahead := mulPointersControl ready layout.2.2.2.2
  have args : PointMulAccess base auth ready mulPointers :=
    fragmentPlacement_fromText (off := 17) (by decide +kernel)
      cursor text0 entry.code ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ ahead.2.2.2.2
  have text1 := fragment_keepsText args entry.code text0
  have table : copied.regs.get .rdx = s.regs.get .rdx := ahead.2.2.2.1.trans layout.2.2.2.1
  have stack : copied.regs.get .rsp = callerStack s 392#64 := ahead.2.1.trans layout.2.1
  have pc1 : copied.rip = base + 23#64 := by
    rw [show copied.rip = _ from ahead.1, cursor, BitVec.add_assoc]
    rfl
  have snap := snapshotWords_admitted copied auth .rdx 256 16 (by decide) ahead.2.2.2.2
    (fun i hi p h => by
      obtain ⟨j, fit, eq⟩ := h
      change j < 8 at fit
      subst p
      rw [table, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.table _ (by omega))
    (fun i hi p h => by
      obtain ⟨j, fit, eq⟩ := h
      change j < 8 at fit
      subst p
      rw [stack, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.writes _ (by omega))
  have snapshot : PointMulAccess base auth copied mulBaseSnapshot :=
    fragmentPlacement_fromText (off := 23) (by decide +kernel) pc1 text1 entry.code snap.1 snap.2.running
  have text2 := fragment_keepsText snapshot entry.code text1
  have sp : selected.regs.get .rsp = callerStack s 392#64 := snap.2.stack.trans stack
  have pc2 : selected.rip = base + 214#64 := by
    rw [show selected.rip = _ from snap.2.pc, pc1, pointSnapshotByteLength, BitVec.add_assoc]
    rfl
  have neutral := neutralPrefix_admitted selected auth 16 snap.2.running (fun i hi p h => by
    obtain ⟨j, fit, eq⟩ := h
    change j < 8 at fit
    subst p
    rw [sp, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.writes _ (by omega))
  have placed : PointMulAccess base auth selected neutralCode :=
    fragmentPlacement_fromText (off := 214) (by decide +kernel) pc2 text2 entry.code neutral.1 neutral.2.2.2
  have text3 := fragment_keepsText placed entry.code text2
  have pc3 : init.rip = base + 357#64 := by
    rw [show init.rip = _ from neutral.2.1, pc2, neutralEntryByteLength, BitVec.add_assoc]
    rfl
  have index := indexCursor init neutral.2.2.2
  have endpoint : PointMulAccess base auth init mulIndexCode :=
    fragmentPlacement_fromText (off := 357) (by decide +kernel) pc3 text3 entry.code
      ⟨⟨[], rfl, by simp⟩, trivial⟩ index.2
  have loc : (mulEntered s).rip = base + 363#64 := by
    rw [show (mulEntered s).rip = _ from index.1, pc3, BitVec.add_assoc]
    rfl
  have reg := mulIndex_effect init neutral.2.2.2
  have path := ((MachineSeedPath.fragment save).trans (MachineSeedPath.fragment args)).trans
    ((MachineSeedPath.fragment snapshot).trans
      ((MachineSeedPath.fragment placed).trans (MachineSeedPath.fragment endpoint)))
  exact ⟨save, args, snapshot, placed, endpoint, path, loc, reg.2.1.trans (neutral.2.2.1.trans sp),
    index.2, reg.2.2⟩

end Crypto.Ed25519.PublicKey.X86_64
