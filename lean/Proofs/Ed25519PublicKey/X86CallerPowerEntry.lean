import Proofs.Ed25519PublicKey.X86CallerPointOutput
import Proofs.Ed25519PublicKey.X86PowerBoundaryTrace
import Proofs.Poly1305.X86AeadEffects

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority callerStack caller_enter_execution enteredCaller entered_caller_state)
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)

structure PowerEntryMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  text : loaded powerImage base s
  code : CodeAuthority powerImage base auth
  pc : s.rip = base
  live : s.ms = none
  writes : FieldWriteBytes auth (callerStack s 72#64) 120
  source : FieldReadBytes auth (s.regs.get .rsi) 32

structure CallerPowerEntryProof (base : Val) (auth : Authority) (s : Cpu) : Prop where
  save : PowerAccess base auth s powerSave
  setup : PowerAccess base auth (powerSaved s) powerSetup
  path : PowerPath base auth s (powerEntered s)
  live : (powerEntered s).ms = none
  rip : (powerEntered s).rip = base + 96#64
  stack : (powerEntered s).regs.get .rsp = callerStack s 72#64
  index : (powerEntered s).regs.get .r12 = 254#64

private theorem powerPush (s : Cpu) (i j : Nat) (valid : i < 6) :
    s.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)) + BitVec.ofNat 64 j =
    callerStack s 72#64 + BitVec.ofNat 64 (120 - 8 * (i + 1) + j) := by
  rw [callerStack, BitVec.sub_sub, ← show BitVec.ofNat 64 120 = 48#64 + 72#64 from rfl,
    BitVec.ofNat_add, ← BitVec.add_assoc]
  have delta : BitVec.ofNat 64 120 - BitVec.ofNat 64 (8 * (i + 1)) =
      BitVec.ofNat 64 (120 - 8 * (i + 1)) := BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)
  rw [← delta, BitVec.sub_eq_add_neg (s.regs.get .rsp), BitVec.sub_eq_add_neg _ (BitVec.ofNat 64 (8 * (i + 1))),
    ← BitVec.add_assoc, BitVec.sub_add_cancel]

open Crypto.Poly1305.X86_64 (storeImmediate store_immediate_effect)

private theorem powerInitStore (s : Cpu) (offset value : Val) (live : s.ms = none) :
    let out := step (storeImmediate .rsp offset value 9) s
    out.rip = s.rip + 9#64 ∧ out.regs = s.regs ∧ out.ms = none := by
  rw [store_immediate_effect s .rsp offset value 9 live]
  exact ⟨rfl, rfl, live⟩

private theorem powerInitIndex (s : Cpu) (live : s.ms = none) :
    let out := step ⟨.mov .d (.reg .r12) (.imm 254#64), 6⟩ s
    out.rip = s.rip + 6#64 ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.regs.get .r12 = 254#64 ∧ out.ms = none := by
  rw [step_mov_reg_imm _ _ _ live]
  simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, live, Value.writeView, Value.trunc]

set_option maxRecDepth 8192 in
private theorem powerLocalInit (s : Cpu) (live : s.ms = none) :
    let out := run powerInit s
    out.rip = s.rip + 42#64 ∧ out.regs.get .rsp = s.regs.get .rsp ∧
    out.regs.get .r12 = 254#64 ∧ out.ms = none := by
  let a := step (storeImmediate .rsp 32#64 1#64 9) s
  let b := step (storeImmediate .rsp 40#64 0#64 9) a
  let c := step (storeImmediate .rsp 48#64 0#64 9) b
  let d := step (storeImmediate .rsp 56#64 0#64 9) c
  let out := step ⟨.mov .d (.reg .r12) (.imm 254#64), 6⟩ d
  have sa := powerInitStore s 32#64 1#64 live
  have sb := powerInitStore a 40#64 0#64 sa.2.2
  have sc := powerInitStore b 48#64 0#64 sb.2.2
  have sd := powerInitStore c 56#64 0#64 sc.2.2
  have si := powerInitIndex d sd.2.2
  change out.rip = _ ∧ out.regs.get .rsp = _ ∧ out.regs.get .r12 = _ ∧ out.ms = _
  refine ⟨?_, si.2.1.trans (congrArg (fun regs : Regs => regs.get .rsp) (sd.2.1.trans
    (sc.2.1.trans (sb.2.1.trans sa.2.1)))), si.2.2.1, si.2.2.2⟩
  rw [show out.rip = _ from si.1, show d.rip = _ from sd.1, show c.rip = _ from sc.1,
    show b.rip = _ from sb.1, show a.rip = _ from sa.1]
  simp only [BitVec.add_assoc]
  rfl

private theorem powerInit_grants {auth s} (live : s.ms = none) (write : FieldWriteBytes auth (s.regs.get .rsp) 64) :
    observedDataGrants auth powerInit s := by
  apply fragmentDataGrants_fromObservations
  · intro i member u
    simp only [powerInit, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro e present a member p region
    have hit : a ∈ (blockObservation powerInit s).flatMap (fun event => event.2.2) :=
      List.mem_flatMap.mpr ⟨e, present, member⟩
    rw [powerInit_observed s live] at hit
    simp only [initEvents, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.mem_nil_iff, or_false] at hit
    obtain ⟨j, upper, eq⟩ := region
    subst p
    rcases hit with rfl | rfl | rfl | rfl
    all_goals change j < 8 at upper
    all_goals rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    · exact write (32 + j) (by omega)
    · exact write (40 + j) (by omega)
    · exact write (48 + j) (by omega)
    · exact write (56 + j) (by omega)

private theorem appendPowerAccess {base auth s first second}
    (a : PowerAccess base auth s first)
    (b : PowerAccess base auth (run first s) second) : PowerAccess base auth s (first ++ second) := by
  induction a with
  | nil => exact b
  | next head _ ih => exact .next head (ih b)

def powerMoved (s : Cpu) := run powerPointers (powerSaved s)

def powerCopied (s : Cpu) := run (snapshotWords .rsi 0 4) (powerMoved s)

structure PowerCopyPrelude (base : Val) (auth : Authority) (s : Cpu) : Prop where
  save : PowerAccess base auth s powerSave
  move : PowerAccess base auth (powerSaved s) powerPointers
  copy : PowerAccess base auth (powerMoved s) (snapshotWords .rsi 0 4)
  text : loaded powerImage base (powerCopied s)
  pc : (powerCopied s).rip = base + 54#64
  live : (powerCopied s).ms = none
  stack : (powerCopied s).regs.get .rsp = callerStack s 72#64

private structure PowerSavePrelude (base : Val) (auth : Authority) (s : Cpu) : Prop where
  access : PowerAccess base auth s powerSave
  text : loaded powerImage base (powerSaved s)
  pc : (powerSaved s).rip = base + 14#64
  live : (powerSaved s).ms = none
  stack : (powerSaved s).regs.get .rsp = callerStack s 72#64
  source : (powerSaved s).regs.get .rsi = s.regs.get .rsi

set_option maxRecDepth 8192 in
private theorem callerPowerSavePrelude {base auth s} (entry : PowerEntryMemory base auth s) :
    PowerSavePrelude base auth s := by
  let saved := powerSaved s
  have made : saved = enteredCaller s 72#64 4 := caller_enter_execution s 72#64 4 entry.live
  have status := entered_caller_state s 72#64 4
  have savedLive : saved.ms = none := by rw [made]; exact status.1.trans entry.live
  have savedSP : saved.regs.get .rsp = callerStack s 72#64 := by rw [made, status.2.2.1, Regs.get_set_same]
  have savedPC : saved.rip = base + 14#64 := by rw [made, status.2.1, entry.pc]; rfl
  have savedSource : saved.regs.get .rsi = s.regs.get .rsi := by
    rw [made, status.2.2.1, Regs.get_set_ne _ _ _ _ (by decide)]
  have save := fragmentPlacement_fromText (off := 0) (decoder := pointDecode) (image := powerImage)
    (code := powerSave) (by decide +kernel) (by rw [BitVec.add_zero]; exact entry.pc) entry.text entry.code
    (callerEnter_granted 72#64 4 entry.live (fun i n p region => by
      obtain ⟨j, fit, eq⟩ := region
      change j < 8 at fit
      subst p
      rw [powerPush s i j n]
      exact entry.writes _ (by omega))) savedLive
  exact ⟨save, fragment_keepsText save entry.code entry.text, savedPC, savedLive, savedSP, savedSource⟩

private structure PowerMovePrelude (base : Val) (auth : Authority) (s : Cpu) : Prop where
  access : PowerAccess base auth (powerSaved s) powerPointers
  text : loaded powerImage base (powerMoved s)
  pc : (powerMoved s).rip = base + 20#64
  live : (powerMoved s).ms = none
  stack : (powerMoved s).regs.get .rsp = callerStack s 72#64
  source : (powerMoved s).regs.get .rsi = s.regs.get .rsi

set_option maxRecDepth 8192 in
private theorem callerPowerMovePrelude {base auth s}
    (save : PowerSavePrelude base auth s) (code : CodeAuthority powerImage base auth) :
    PowerMovePrelude base auth s := by
  let saved := powerSaved s
  let moved := powerMoved s
  have ptr := powerPointers_view saved save.live
  have pc : moved.rip = base + 20#64 := by rw [show moved.rip = _ from ptr.1, save.pc, BitVec.add_assoc]; rfl
  have placed : PowerAccess base auth saved powerPointers :=
    fragmentPlacement_fromText (off := 14) (by decide +kernel) save.pc save.text code
      (by exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩) ptr.2.2.2
  exact ⟨placed, fragment_keepsText placed code save.text, pc, ptr.2.2.2,
    ptr.2.1.trans save.stack, ptr.2.2.1.trans save.source⟩

set_option maxRecDepth 8192 in
private theorem powerSnapshotAdmission (auth : Authority) (u : Cpu) (live : u.ms = none)
    (read : FieldReadBytes auth (u.regs.get .rsi) 32)
    (write : FieldWriteBytes auth (u.regs.get .rsp) 32) :
    observedDataGrants auth (snapshotWords .rsi 0 4) u ∧
      SnapshotWordControl .rsi u (run (snapshotWords .rsi 0 4) u) (snapshotLength 0 4) := by
  exact snapshotWords_admitted u auth .rsi 0 4 (by decide) live (by
    intro i fit p region
    obtain ⟨j, bound, eq⟩ := region
    change j < 8 at bound
    subst p
    change canonical (u.regs.get .rsi + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) = true ∧ _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact read (8 * i + j) (by omega)) (by
    intro i fit p region
    obtain ⟨j, bound, eq⟩ := region
    change j < 8 at bound
    subst p
    simp only [Nat.zero_add]
    change canonical (u.regs.get .rsp + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) = true ∧ _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact write (8 * i + j) (by omega))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem callerPowerCopyPrelude {base auth s} (entry : PowerEntryMemory base auth s) :
    PowerCopyPrelude base auth s := by
  let moved := powerMoved s
  let copied := powerCopied s
  have save := callerPowerSavePrelude entry
  have move := callerPowerMovePrelude save entry.code
  have source : FieldReadBytes auth (moved.regs.get .rsi) 32 := move.source.symm ▸ entry.source
  have target : FieldWriteBytes auth (moved.regs.get .rsp) 32 :=
    move.stack.symm ▸ (fun j fit => entry.writes j (by omega))
  have capture := powerSnapshotAdmission auth moved move.live source target
  have copiedPC : copied.rip = base + 54#64 := by
    rw [show copied.rip = _ from capture.2.pc, move.pc, BitVec.add_assoc]; rfl
  have copyPlace : PowerAccess base auth moved (snapshotWords .rsi 0 4) :=
    fragmentPlacement_fromText (off := 20) (by decide +kernel) move.pc move.text entry.code capture.1 capture.2.running
  exact ⟨save.access, move.access, copyPlace, fragment_keepsText copyPlace entry.code move.text,
    copiedPC, capture.2.running, capture.2.stack.trans move.stack⟩

private theorem powerSetupCopied (s : Cpu) :
    run (powerPointers ++ snapshotWords .rsi 0 4) (powerSaved s) = powerCopied s :=
  List.foldl_append

theorem powerEnteredCopied (s : Cpu) :
    powerEntered s = run powerInit (powerCopied s) := by
  unfold powerEntered
  rw [setupSplit]
  change run ((powerPointers ++ snapshotWords .rsi 0 4) ++ powerInit) (powerSaved s) = _
  rw [show run ((powerPointers ++ snapshotWords .rsi 0 4) ++ powerInit) (powerSaved s) =
    run powerInit (run (powerPointers ++ snapshotWords .rsi 0 4) (powerSaved s)) from List.foldl_append]
  rw [powerSetupCopied]

set_option maxRecDepth 8192 in
private theorem callerPowerInitFragment {base auth s} (code : CodeAuthority powerImage base auth)
    (pre : PowerCopyPrelude base auth s)
    (write : FieldWriteBytes auth (callerStack s 72#64) 120) :
    PowerAccess base auth (powerCopied s) powerInit := by
  have step := powerLocalInit (powerCopied s) pre.live
  exact fragmentPlacement_fromText (off := 54) (decoder := pointDecode) (image := powerImage)
    (code := powerInit) (by decide +kernel) pre.pc pre.text code
    (powerInit_grants pre.live (fun j fit => by rw [pre.stack]; exact write j (by omega))) step.2.2.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem callerPowerEntry_fromMemory {base auth s} (entry : PowerEntryMemory base auth s) :
    CallerPowerEntryProof base auth s := by
  let pre := callerPowerCopyPrelude entry
  have advance := powerLocalInit (powerCopied s) pre.live
  have initPlace := callerPowerInitFragment entry.code pre entry.writes
  have front : PowerAccess base auth (powerSaved s) (powerPointers ++ snapshotWords .rsi 0 4) :=
    appendPowerAccess pre.move pre.copy
  have setup : PowerAccess base auth (powerSaved s) powerSetup := by
    rw [setupSplit]
    apply appendPowerAccess front
    rw [powerSetupCopied]
    exact initPlace
  have firstPath : PowerPath base auth s (powerSaved s) := .fragment (MachineSeedPath.fragment pre.save)
  have secondPath : PowerPath base auth (powerSaved s) (powerEntered s) := .fragment (MachineSeedPath.fragment setup)
  have resultLive : (powerEntered s).ms = none := (powerEnteredCopied s).symm ▸ advance.2.2.2
  have resultStack : (powerEntered s).regs.get .rsp = callerStack s 72#64 :=
    (powerEnteredCopied s).symm ▸ advance.2.1.trans pre.stack
  have resultIndex : (powerEntered s).regs.get .r12 = 254#64 := (powerEnteredCopied s).symm ▸ advance.2.2.1
  have resultPC : (powerEntered s).rip = base + 96#64 := by
    rw [powerEnteredCopied, advance.1, pre.pc, BitVec.add_assoc]
    rfl
  exact ⟨pre.save, setup, .trans firstPath secondPath, resultLive, resultPC, resultStack, resultIndex⟩

end Crypto.Ed25519.PublicKey.X86_64
