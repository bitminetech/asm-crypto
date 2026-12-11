import Proofs.Ed25519PointMul.X86MaskReplay
import Proofs.Ed25519PointMul.X86Select
import Proofs.Ed25519PointMul.X86Latch

namespace Crypto.Ed25519.PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64 (blockObservation)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Ed25519.PublicKey.X86_64
  (checkedFragment fragmentPlacement_fromText fragmentDataGrants_fromObservations observedDataGrants)

def ReadBytes (auth : Authority) (p : Val) (n : Nat) : Prop :=
  ∀ i < n, canonical (p + BitVec.ofNat 64 i) = true ∧ auth.readable (p + BitVec.ofNat 64 i)

def WriteBytes (auth : Authority) (p : Val) (n : Nat) : Prop :=
  ∀ i < n, canonical (p + BitVec.ofNat 64 i) = true ∧ auth.writable (p + BitVec.ofNat 64 i)

def selectEvents (pc sp : Val) (i : Fin 16) : List Event :=
  let addr := sp + wordOffset i.val
  [(pc, mulSelectWord[0]!, [⟨false, addr, 8⟩]),
    (pc + 4#64, mulSelectWord[1]!, [⟨false, addr + 128#64, 8⟩]),
    (pc + 12#64, mulSelectWord[2]!, []),
    (pc + 15#64, mulSelectWord[3]!, []),
    (pc + 18#64, mulSelectWord[4]!, []),
    (pc + 21#64, mulSelectWord[5]!, [⟨true, addr, 8⟩]),
    (pc + 25#64, mulSelectWord[6]!, []),
    (pc + 28#64, mulSelectWord[7]!, []),
    (pc + 31#64, mulSelectWord[8]!, [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem selectWord_observed (s : Cpu) (i : Fin 16) (live : s.ms = none)
    (cursor : s.regs.get .rcx = wordOffset i.val) :
    blockObservation mulSelectWord s = selectEvents s.rip (s.regs.get .rsp) i := by
  simp (config := {decide := true}) [blockObservation, selectEvents, mulSelectWord, selectLeft, selectRight,
    localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live,
    Op.lockIllegal, Operand.isMem, wellFormed2, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Cpu.readMem, Cpu.writeMem, Cpu.setFlags, Ea.addr, Ea.offset, Scale.toVal,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, cursor]

private theorem selectionGrant (s : Cpu) (auth : Authority) (i : Fin 16) (live : s.ms = none)
    (cursor : s.regs.get .rcx = wordOffset i.val)
    (left : ReadBytes auth (s.regs.get .rsp) 256) (write : WriteBytes auth (s.regs.get .rsp) 128) :
    observedDataGrants auth mulSelectWord s := by
  apply fragmentDataGrants_fromObservations
  · intro instr member u
    simp only [mulSelectWord, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro event seen a member p contains
    have access : a ∈ (blockObservation mulSelectWord s).flatMap (fun e => e.2.2) :=
      List.mem_flatMap.mpr ⟨event, seen, member⟩
    rw [selectWord_observed s i live cursor] at access
    simp only [selectEvents, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.mem_nil_iff, or_false] at access
    obtain ⟨j, fit, addr⟩ := contains
    subst p
    have h := i.isLt
    rcases access with rfl | rfl | rfl
    all_goals change j < 8 at fit
    all_goals simp only [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    · exact left (8 * i.val + j) (by omega)
    · exact left (8 * i.val + 128 + j) (by omega)
    · exact write (8 * i.val + j) (by omega)

def selectorEvents (pc sp : Val) : (n : Nat) → n ≤ 16 → List Event
  | 0, _ => []
  | n + 1, bound => selectorEvents pc sp n (by omega) ++ selectEvents pc sp ⟨n, by omega⟩

theorem selectorEvents_count (pc sp : Val) (n : Nat) (bound : n ≤ 16) :
    (selectorEvents pc sp n bound).length = n * 9 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [selectorEvents, List.length_append, ih (by omega)]
    have next : (selectEvents pc sp ⟨n, by omega⟩).length = 9 := rfl
    rw [next]
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem selectReplay {base : Val} {auth : Authority} {s : Cpu} {pick : Bool}
    (code : CodeAuthority pointMulImage base auth) (text : loaded pointMulImage base s)
    (pc : s.rip = base + 430#64) (ready : SelectLoopPlacement s pick)
    (left : ReadBytes auth (s.regs.get .rsp) 256) (write : WriteBytes auth (s.regs.get .rsp) 128)
    (n : Nat) (bound : n ≤ 16) :
    NativePath base auth s (selectorEvents s.rip (s.regs.get .rsp) n bound) (selectPrefix s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    let i : Fin 16 := ⟨n, by omega⟩
    let mid := selectPrefix s n
    have old := ih (by omega)
    have view := selectPrefix_effect s pick ready n (by omega)
    have after := selectPrefix_effect s pick ready (n + 1) bound
    have midPC : mid.rip = s.rip := by rw [show mid.rip = _ from view.pc, if_pos (by omega : n < 16), BitVec.add_zero]
    have grant := selectionGrant mid auth i view.live view.cursor (view.stack.symm ▸ left) (view.stack.symm ▸ write)
    have place := fragmentPlacement_fromText (decoder := pointDecode) (off := 430)
      (by decide +kernel) (midPC.trans pc) (old.keepsLoaded code text) code grant after.live
    obtain ⟨events, ran, _, seen⟩ := NativePath.ofSeedAccess place
    rw [seen, selectWord_observed mid i view.live view.cursor, midPC, show mid.regs.get .rsp = _ from view.stack] at ran
    exact old.append ran

def latchEvents (pc : Val) : List Event :=
  [(pc, mulLatchCode[0]!, []), (pc + 3#64, mulLatchCode[1]!, [])]

set_option maxRecDepth 8192 in
theorem latchReplay {base : Val} {auth : Authority} {s : Cpu}
    (code : CodeAuthority pointMulImage base auth) (text : loaded pointMulImage base s)
    (pc : s.rip = base + 463#64) (live : s.ms = none) :
    NativePath base auth s (latchEvents s.rip) (run mulLatchCode s) := by
  let first : Instr := ⟨.un .dec .d (.reg .r12), 3⟩
  let branch : Instr := ⟨.jcc .ge (-105#64), 2⟩
  let mid := step first s
  have a := replayControl (i := first) code text 463 (by decide +kernel) (by decide)
    pc live (by decide +kernel) (.dec .d .r12 3)
  have effect := step_dec_reg .d .r12 (s := s) (len := 3) live
  have midPC : mid.rip = s.rip + 3#64 := congrArg Cpu.rip effect
  have cursor : mid.rip = base + 466#64 := by rw [midPC, pc, BitVec.add_assoc]; rfl
  have awake : mid.ms = none := (congrArg Cpu.ms effect).trans live
  have b := replayControl (i := branch) code (a.keepsLoaded code text) 466 (by decide +kernel) (by decide)
    cursor awake (by decide +kernel) (.branch .ge _ 2)
  rw [midPC] at b
  exact a.append b

end Crypto.Ed25519.PointMul.X86_64
