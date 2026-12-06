import Proofs.Ed25519FePow.X86CallResult
import Proofs.Ed25519FePow.X86LoopMultiply
import Proofs.Ed25519PublicKey.X86CallerPowerEntry

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64
  (CodeAuthority callerStack enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.SHA512Block.X86_64 (MachineSeedPath)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Ed25519.PublicKey.X86_64
  (FieldReadBytes FieldWriteBytes SnapshotWordControl callerEnter_granted snapshotWords_admitted
    fragmentPlacement_fromText fragment_keepsText powerPush powerLocalInit powerInit_grants
    powerSave powerInit snapshotWords pointDecode)

structure EntryMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  text : loaded powerImage base s
  code : CodeAuthority powerImage base auth
  pc : s.rip = base
  live : s.ms = none
  writes : FieldWriteBytes auth (callerStack s 72#64) 120
  source : FieldReadBytes auth (s.regs.get .rdi) 32

structure EntryRun (base : Val) (auth : Authority) (s : Cpu) : Prop where
  save : PowerAccess base auth s powerSave
  moves : PowerAccess base auth (powerSaved s) powerArguments
  snapshot : PowerAccess base auth (powerSnapshotStart s) (snapshotWords .rdi 0 4)
  init : PowerAccess base auth (powerSnapshot s) powerInit
  path : PowerPath base auth s (powerEntered s)
  pc : (powerEntered s).rip = base + 96#64
  stack : (powerEntered s).regs.get .rsp = callerStack s 72#64
  counter : (powerEntered s).regs.get .r12 = 254#64
  live : (powerEntered s).ms = none
  text : loaded powerImage base (powerEntered s)

theorem moved_pc (s : Cpu) (live : s.ms = none) : (run powerArguments s).rip = s.rip + 6#64 := by
  let mid := step (move .rbx .rdx) s
  have first := move_effect s .rbx .rdx live
  have next : mid.ms = none := (congrArg Cpu.ms first).trans live
  change (step (move .r13 .rsi) mid).rip = _
  rw [move_effect mid .r13 .rsi next, show mid = _ from first, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem run_entry {base auth s} (entry : EntryMemory base auth s) : EntryRun base auth s := by
  let saved := powerSaved s
  have made : saved = enteredCaller s 72#64 4 := caller_enter_execution s 72#64 4 entry.live
  have savedState := entered_caller_state s 72#64 4
  have savedLive : saved.ms = none := by rw [made]; exact savedState.1.trans entry.live
  have savedSP : saved.regs.get .rsp = callerStack s 72#64 := by rw [made, savedState.2.2.1, Regs.get_set_same]
  have savedPC : saved.rip = base + 14#64 := by rw [made, savedState.2.1, entry.pc]; rfl
  have savedSource : saved.regs.get .rdi = s.regs.get .rdi := by
    rw [made, savedState.2.2.1, Regs.get_set_ne _ _ _ _ (by decide)]
  have save := fragmentPlacement_fromText (off := 0) (decoder := pointDecode) (image := powerImage)
    (code := powerSave) (by decide +kernel) (by rw [BitVec.add_zero]; exact entry.pc) entry.text entry.code
    (callerEnter_granted 72#64 4 entry.live (fun i n p region => by
      obtain ⟨j, fit, eq⟩ := region
      change j < 8 at fit
      subst p
      rw [powerPush s i j n]
      exact entry.writes _ (by omega))) savedLive
  have savedText := fragment_keepsText save entry.code entry.text
  let moved := powerSnapshotStart s
  have views := argument_moves saved savedLive
  have movedRegs : moved.regs = (saved.regs.set .rbx (saved.regs.get .rdx)).set .r13 (saved.regs.get .rsi) := views.1
  have movedLive : moved.ms = none := views.2.2
  have movedStack : moved.regs.get .rsp = callerStack s 72#64 := by
    rw [movedRegs, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide), savedSP]
  have movedSource : moved.regs.get .rdi = s.regs.get .rdi := by
    rw [movedRegs, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide), savedSource]
  have move : PowerAccess base auth saved powerArguments :=
    fragmentPlacement_fromText (off := 14) (by decide +kernel) savedPC savedText entry.code
      (by exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩) movedLive
  have movedText := fragment_keepsText move entry.code savedText
  have movedPC : moved.rip = base + 20#64 := by
    rw [show moved.rip = _ from moved_pc saved savedLive, savedPC, BitVec.add_assoc]
    rfl
  let copied := powerSnapshot s
  have capture := snapshotWords_admitted moved auth .rdi 0 4 (by decide) movedLive (by
    intro i fit p region
    obtain ⟨j, bound, eq⟩ := region
    change j < 8 at bound
    subst p
    change canonical (moved.regs.get .rdi + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) = true ∧ _
    rw [movedSource, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.source (8 * i + j) (by omega)) (by
    intro i fit p region
    obtain ⟨j, bound, eq⟩ := region
    change j < 8 at bound
    subst p
    simp only [Nat.zero_add]
    change canonical (moved.regs.get .rsp + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) = true ∧ _
    rw [movedStack, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.writes (8 * i + j) (by omega))
  have copiedPC : copied.rip = base + 54#64 := by
    rw [show copied.rip = _ from capture.2.pc, movedPC, BitVec.add_assoc]
    rfl
  have copiedSP : copied.regs.get .rsp = callerStack s 72#64 := capture.2.stack.trans movedStack
  have copiedLive : copied.ms = none := capture.2.running
  have copy : PowerAccess base auth moved (snapshotWords .rdi 0 4) :=
    fragmentPlacement_fromText (off := 20) (by decide +kernel) movedPC movedText entry.code capture.1 copiedLive
  have copyText := fragment_keepsText copy entry.code movedText
  have finish := powerLocalInit copied copiedLive
  have init : PowerAccess base auth copied powerInit :=
    fragmentPlacement_fromText (off := 54) (by decide +kernel) copiedPC copyText entry.code
      (powerInit_grants copiedLive (fun j fit => by rw [copiedSP]; exact entry.writes j (by omega))) finish.2.2.2
  have setup : powerEntered s = run powerInit copied := setup_code s
  have path : PowerPath base auth s (run powerInit copied) :=
    .trans (.fragment (MachineSeedPath.fragment save))
      (.trans (.fragment (MachineSeedPath.fragment move))
        (.trans (.fragment (MachineSeedPath.fragment copy)) (.fragment (MachineSeedPath.fragment init))))
  have position : (run powerInit copied).rip = base + 96#64 := by
    rw [finish.1, copiedPC, BitVec.add_assoc]
    rfl
  refine ⟨save, move, copy, init, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [setup]
  · exact path
  · exact position
  · exact finish.2.1.trans copiedSP
  · exact finish.2.2.1
  · exact finish.2.2.2
  · exact fragment_keepsText init entry.code copyText

end Crypto.Ed25519.FePow.X86_64
