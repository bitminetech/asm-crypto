import Proofs.AES128CTR.X86CtrCopyLoop
import Proofs.AES128CTR.X86PublicFragment

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20 (atByte atByte_add)
open Crypto.ChaCha20.X86_64 (CopyWidth execute)
open Crypto.Poly1305.X86_64 (Readable Writable DataPermitted)

theorem xor_at (base : Val) (off : Nat) :
    ctrXorPC base off = CtrRoutine.xor.address base + BitVec.ofNat 64 off := by
  rw [ctrXorPC, CtrRoutine.address, CtrRoutine.offset, BitVec.ofNat_add, BitVec.add_assoc]

structure CtrCopyPermissions (a : Authority) (s : Cpu) (n : Nat) : Prop where
  source : ∀ i < n, Readable a (atByte (copySource s) i)
  stream : ∀ i < n, Readable a (atByte (copyStream s) i)
  target : ∀ i < n, Writable a (atByte (copyTarget s) i)

set_option maxRecDepth 8192 in
theorem copy_fragments_checked (w : CopyWidth) :
    checkFragment .xor (ctrCopyGuardOffset w) (ctrCopyGuard w) = true ∧
    checkFragment .xor (ctrCopyBodyOffset w) (copyInstructions w) = true ∧
    checkFragment .xor (ctrCopyLatchOffset w) (ctrCopyLatch w) = true := by
  cases w <;> decide +kernel

private theorem guard_data (a : Authority) (w : CopyWidth) (s : Cpu) : DataGrants a (ctrCopyGuard w) s := by
  cases w <;> exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩

private theorem latch_data (a : Authority) (w : CopyWidth) (s : Cpu) : DataGrants a (ctrCopyLatch w) s := by
  cases w <;>
    exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩

def ctrCopyStepEvents (w : CopyWidth) (s : Cpu) : List Crypto.X86_64.Event :=
  let ready := execute (ctrCopyGuard w) s
  let copied := execute (copyInstructions w) ready
  (observations (ctrCopyGuard w) s ++ observations (copyInstructions w) ready) ++ observations (ctrCopyLatch w) copied

def ctrCopyLoopEvents (w : CopyWidth) : Nat → Cpu → List Crypto.X86_64.Event
  | 0, _ => []
  | n + 1, s => ctrCopyStepEvents w s ++ ctrCopyLoopEvents w n (ctrCopyStep w s)

def ctrCopyEvents (s : Cpu) : List Crypto.X86_64.Event :=
  ((ctrCopyLoopEvents .word (ctrCopyCount s / 8) s ++ observations (ctrCopyGuard .word) (ctrCopyWords s)) ++
    ctrCopyLoopEvents .byte (ctrCopyCount s % 8) (ctrCopyTail s)) ++ observations (ctrCopyGuard .byte) (ctrCopyBytes s)

set_option maxRecDepth 8192 in
theorem ctr_copy_step_observed (base : Val) (a : Authority) (w : CopyWidth) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = ctrXorPC base (ctrCopyGuardOffset w)) (enough : w.bytes ≤ ctrCopyCount s)
    (targets : CtrCopyTargets base w) (permissions : CtrCopyPermissions a s w.bytes)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (ctrCopyStepEvents w s) (ctrCopyStep w s) ∧ (ctrCopyStepEvents w s).length = 10 := by
  let ready := execute (ctrCopyGuard w) s
  let copied := execute (copyInstructions w) ready
  have check := copy_fragments_checked w
  obtain ⟨regs, _, readyLive, cursor⟩ := ctr_copy_guard_effect base w s live pc targets.done
  have guarded := fragment_observed check.1 (pc.trans (xor_at base _)) code entry (guard_data a w s) readyLive
  have admitted : ready.rip = ctrXorPC base (ctrCopyBodyOffset w) := by
    have width : w.bytes ≤ (s.regs.get .rcx).toNat := enough
    rw [show ready.rip = _ from cursor, if_neg (Nat.not_lt_of_le width)]
  have source : DataPermitted a ⟨false, copySource ready, w.bytes⟩ := by
    rintro _ ⟨i, hi, rfl⟩
    unfold copySource
    rw [regs]
    exact permissions.source i hi
  have stream : DataPermitted a ⟨false, copyStream ready, w.bytes⟩ := by
    rintro _ ⟨i, hi, rfl⟩
    unfold copyStream
    rw [regs]
    exact permissions.stream i hi
  have target : DataPermitted a ⟨true, copyTarget ready, w.bytes⟩ := by
    rintro _ ⟨i, hi, rfl⟩
    unfold copyTarget
    rw [regs]
    exact permissions.target i hi
  obtain ⟨_, copiedLive, pos, _⟩ := copy_effect w ready readyLive
  have copying := fragment_observed check.2.1 (admitted.trans (xor_at base _))
    (guarded.keeps_code entry code) entry (copy_body_data a w ready readyLive source stream target) copiedLive
  have prefixRun := guarded.append copying
  have atLatch : copied.rip = ctrXorPC base (ctrCopyLatchOffset w) := by
    rw [show copied.rip = _ from pos, admitted]
    cases w with
    | word => exact ctr_pc_plus base 0x99 12
    | byte => exact ctr_pc_plus base 0xc0 11
  obtain ⟨_, _, latchLive, _⟩ := ctr_copy_latch_effect base w copied copiedLive atLatch targets.enter
  have latched := fragment_observed check.2.2 (atLatch.trans (xor_at base _))
    (prefixRun.keeps_code entry code) entry (latch_data a w copied) latchLive
  refine ⟨prefixRun.append latched, ?_⟩
  simp only [ctrCopyStepEvents, List.length_append, observations_length]
  cases w <;> rfl

attribute [local irreducible] ctrCopyStep

set_option maxRecDepth 8192 in
theorem ctr_copy_loop_observed (base : Val) (a : Authority) (w : CopyWidth) (n : Nat) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = ctrXorPC base (ctrCopyGuardOffset w)) (enough : w.bytes * n ≤ ctrCopyCount s)
    (targets : CtrCopyTargets base w) (permissions : CtrCopyPermissions a s (w.bytes * n))
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (ctrCopyLoopEvents w n s) (ctrCopyLoop w n s) ∧ (ctrCopyLoopEvents w n s).length = 10 * n := by
  induction n generalizing s with
  | zero => exact ⟨.nil s, rfl⟩
  | succ n ih =>
    let next := ctrCopyStep w s
    have allowed : w.bytes ≤ w.bytes * (n + 1) := by rw [Nat.mul_succ]; omega
    have room : w.bytes ≤ ctrCopyCount s := le_trans allowed enough
    have firstRights : CtrCopyPermissions a s w.bytes :=
      ⟨fun i hi => permissions.source i (by omega), fun i hi => permissions.stream i (by omega),
        fun i hi => permissions.target i (by omega)⟩
    obtain ⟨front, frontSize⟩ := ctr_copy_step_observed base a w s live pc room targets firstRights code entry
    have effect := ctr_copy_step_effect base w s live pc room targets
    have smaller : w.bytes * n ≤ ctrCopyCount next := by
      rw [show ctrCopyCount next = _ from effect.count]
      rw [Nat.mul_succ] at enough
      omega
    have remaining : CtrCopyPermissions a next (w.bytes * n) := by
      constructor
      · intro i hi
        rw [show copySource next = _ from effect.source, atByte_add]
        exact permissions.source _ (by rw [Nat.mul_succ]; omega)
      · intro i hi
        rw [show copyStream next = _ from effect.stream, atByte_add]
        exact permissions.stream _ (by rw [Nat.mul_succ]; omega)
      · intro i hi
        rw [show copyTarget next = _ from effect.target, atByte_add]
        exact permissions.target _ (by rw [Nat.mul_succ]; omega)
    obtain ⟨back, tailSize⟩ := ih next effect.live effect.pc smaller remaining (front.keeps_code entry code)
    exact ⟨front.append back, by rw [ctrCopyLoopEvents, List.length_append, frontSize, tailSize, Nat.mul_succ, Nat.add_comm]⟩

set_option maxRecDepth 8192 in
theorem ctr_copy_chunk_observed (base : Val) (a : Authority) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = ctrXorPC base 0x93) (apart : CopySeparation s (ctrCopyCount s))
    (word : CtrCopyTargets base .word) (byte : CtrCopyTargets base .byte)
    (permissions : CtrCopyPermissions a s (ctrCopyCount s)) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (ctrCopyEvents s) (ctrCopyChunk s) ∧
      (ctrCopyEvents s).length = 10 * (ctrCopyCount s / 8) + 10 * (ctrCopyCount s % 8) + 4 := by
  let count := ctrCopyCount s
  let full := 8 * (count / 8)
  let rest := count % 8
  let words := ctrCopyWords s
  let tail := ctrCopyTail s
  let bytes := ctrCopyBytes s
  have sum : full + rest = count := by dsimp [full, rest]; omega
  have within : full ≤ count := by omega
  have wordApart : CopySeparation s full :=
    ⟨fun i hi j hj => apart.source i (by omega) j (by omega), fun i hi j hj => apart.stream i (by omega) j (by omega)⟩
  have first : CtrCopyResult base .word full s words := ctr_copy_loop_effect base .word (count / 8) s live pc within wordApart word
  have wordsAllowed : CtrCopyPermissions a s full :=
    ⟨fun i hi => permissions.source i (by omega), fun i hi => permissions.stream i (by omega),
      fun i hi => permissions.target i (by omega)⟩
  obtain ⟨ranWords, headSize⟩ := ctr_copy_loop_observed base a .word (count / 8) s live pc within word wordsAllowed code entry
  have started : CtrNativeRun base a s (ctrCopyLoopEvents .word (count / 8) s) words := ranWords
  have remainder : ctrCopyCount words = rest := by rw [first.count]; omega
  obtain ⟨regs, _, tailLive, tailPC⟩ := ctr_copy_guard_effect base .word words first.live first.pc word.done
  have small : (words.regs.get .rcx).toNat < 8 := by
    change ctrCopyCount words < 8
    rw [remainder]
    exact Nat.mod_lt _ (by decide)
  have beginTail : tail.rip = ctrXorPC base 0xb7 := by
    rw [show tail.rip = _ from tailPC]
    simp only [CopyWidth.bytes, if_pos small, ctrCopyExitOffset]
  have throughGuard := fragment_observed (copy_fragments_checked .word).1 (first.pc.trans (xor_at base _))
    (started.keeps_code entry code) entry (guard_data a .word words) tailLive
  have prefixRun := started.append throughGuard
  have tailRegs : tail.regs = words.regs := regs
  have source : copySource tail = atByte (copySource s) full := by unfold copySource; rw [tailRegs]; exact first.source
  have stream : copyStream tail = atByte (copyStream s) full := by unfold copyStream; rw [tailRegs]; exact first.stream
  have target : copyTarget tail = atByte (copyTarget s) full := by unfold copyTarget; rw [tailRegs]; exact first.target
  have tailCount : ctrCopyCount tail = rest := by unfold ctrCopyCount; rw [tailRegs]; exact remainder
  have tailRoom : CopyWidth.byte.bytes * rest ≤ ctrCopyCount tail := by
    simp only [CopyWidth.bytes, Nat.one_mul, tailCount, Nat.le_refl]
  have tailApart : CopySeparation tail (CopyWidth.byte.bytes * rest) := by
    simp only [CopyWidth.bytes, Nat.one_mul]
    constructor
    · intro i hi j hj
      rw [source, target, atByte_add, atByte_add]
      exact apart.source _ (by omega) _ (by omega)
    · intro i hi j hj
      rw [stream, target, atByte_add, atByte_add]
      exact apart.stream _ (by omega) _ (by omega)
  have byteRights : CtrCopyPermissions a tail (CopyWidth.byte.bytes * rest) := by
    simp only [CopyWidth.bytes, Nat.one_mul]
    constructor
    · intro i hi; rw [source, atByte_add]; exact permissions.source _ (by omega)
    · intro i hi; rw [stream, atByte_add]; exact permissions.stream _ (by omega)
    · intro i hi; rw [target, atByte_add]; exact permissions.target _ (by omega)
  obtain ⟨ranBytes, byteSize⟩ := ctr_copy_loop_observed base a .byte rest tail tailLive beginTail tailRoom byte byteRights
    (prefixRun.keeps_code entry code) entry
  have throughBytes := prefixRun.append ranBytes
  have after := ctr_copy_loop_effect base .byte rest tail tailLive beginTail tailRoom tailApart byte
  have liveEnd := (ctr_copy_guard_effect base .byte bytes after.live after.pc byte.done).2.2.1
  have byteGuard := fragment_observed (copy_fragments_checked .byte).1
    (after.pc.trans (xor_at base _)) (throughBytes.keeps_code entry code) entry (guard_data a .byte bytes) liveEnd
  change (ctrCopyLoopEvents .word (ctrCopyCount s / 8) s).length = _ at headSize
  change (ctrCopyLoopEvents .byte (ctrCopyCount s % 8) (ctrCopyTail s)).length = _ at byteSize
  refine ⟨throughBytes.append byteGuard, ?_⟩
  simp only [ctrCopyEvents, List.length_append, observations_length, headSize, byteSize,
    show (ctrCopyGuard .word).length = 2 from rfl, show (ctrCopyGuard .byte).length = 2 from rfl]
  dsimp only [count, rest]
  omega

theorem ctr_copy_chunk_native (base : Val) (a : Authority) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = ctrXorPC base 0x93) (apart : CopySeparation s (ctrCopyCount s))
    (word : CtrCopyTargets base .word) (byte : CtrCopyTargets base .byte)
    (permissions : CtrCopyPermissions a s (ctrCopyCount s)) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    ∃ events, CtrNativeRun base a s events (ctrCopyChunk s) ∧
      events.length = 10 * (ctrCopyCount s / 8) + 10 * (ctrCopyCount s % 8) + 4 :=
  ⟨_, ctr_copy_chunk_observed base a s live pc apart word byte permissions code entry⟩

private theorem copy_guard_public (w : CopyWidth) {s t : Cpu} (pc : s.rip = t.rip)
    (left : (execute (ctrCopyGuard w) s).ms = none) (right : (execute (ctrCopyGuard w) t).ms = none) :
    observations (ctrCopyGuard w) s = observations (ctrCopyGuard w) t := by
  cases w
  · exact public_final_instruction_of_live (known := []) (ops := (ctrCopyGuard .word).take 1) ⟨pc, by simp⟩
      (by decide +kernel) left right (fun _ => rfl)
  · exact public_final_instruction_of_live (known := []) (ops := (ctrCopyGuard .byte).take 1) ⟨pc, by simp⟩
      (by decide +kernel) left right (fun _ => rfl)

def ctrCopyRegisters : List GPR := [.rbp, .r12, .rsp, .rdx, .rcx]

private theorem copy_result_public (base : Val) (w : CopyWidth) (n : Nat) {s t u v : Cpu}
    (same : PublicRegisters ctrCopyRegisters s t) (left : CtrCopyResult base w n s u) (right : CtrCopyResult base w n t v) :
    PublicRegisters ctrCopyRegisters u v := by
  have sp := same.values .rsp (by simp [ctrCopyRegisters])
  have spS := left.registers .rsp (by unfold ctrCopyKeeps; decide)
  have spT := right.registers .rsp (by unfold ctrCopyKeeps; decide)
  refine ⟨left.pc.trans right.pc.symm, ?_⟩
  intro r member
  simp only [ctrCopyRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · change copySource u = copySource v
    rw [left.source, right.source, copySource, copySource, same.values .rbp (by simp [ctrCopyRegisters])]
  · change copyTarget u = copyTarget v
    rw [left.target, right.target, copyTarget, copyTarget, same.values .r12 (by simp [ctrCopyRegisters])]
  · exact spS.trans (sp.trans spT.symm)
  · have stream : copyStream u = copyStream v := by
      rw [left.stream, right.stream, copyStream, copyStream, sp, same.values .rdx (by simp [ctrCopyRegisters])]
    unfold copyStream at stream
    rw [spS, spT, sp] at stream
    exact (BitVec.add_right_inj _).mp stream
  · apply BitVec.eq_of_toNat_eq
    change ctrCopyCount u = ctrCopyCount v
    rw [left.count, right.count, ctrCopyCount, ctrCopyCount, same.values .rcx (by simp [ctrCopyRegisters])]

private theorem copy_guard_registers (base : Val) (w : CopyWidth) {s t : Cpu} (same : PublicRegisters ctrCopyRegisters s t)
    (liveS : s.ms = none) (liveT : t.ms = none) (pc : s.rip = ctrXorPC base (ctrCopyGuardOffset w))
    (targets : CtrCopyTargets base w) :
    PublicRegisters ctrCopyRegisters (execute (ctrCopyGuard w) s) (execute (ctrCopyGuard w) t) := by
  obtain ⟨regsS, _, _, cursorS⟩ := ctr_copy_guard_effect base w s liveS pc targets.done
  obtain ⟨regsT, _, _, cursorT⟩ := ctr_copy_guard_effect base w t liveT (same.pc.symm.trans pc) targets.done
  exact ⟨by rw [cursorS, cursorT, same.values .rcx (by simp [ctrCopyRegisters])],
    fun r member => by rw [regsS, regsT]; exact same.values r member⟩

private theorem copy_body_public (w : CopyWidth) {s t : Cpu} (same : PublicRegisters ctrCopyRegisters s t)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (left : (execute (copyInstructions w) s).ms = none) (right : (execute (copyInstructions w) t).ms = none) :
    observations (copyInstructions w) s = observations (copyInstructions w) t ∧
      PublicRegisters ctrCopyRegisters (execute (copyInstructions w) s) (execute (copyInstructions w) t) := by
  let load := copyLoad w
  let rest := (copyInstructions w).drop 1
  have form : operationChecked load = true := by cases w <;> decide +kernel
  have addresses := public_accesses same load (operation_checked form) (by cases w <;> decide +kernel)
  have straight : linear load = true := by cases w <;> decide +kernel
  obtain ⟨startedS, regsS⟩ := copy_load_frame w s liveS
  obtain ⟨startedT, regsT⟩ := copy_load_frame w t liveT
  have ready : PublicRegisters ctrCopyRegisters (step load s) (step load t) := by
    refine ⟨by rw [(operation_checked form).next_pc liveS startedS straight,
      (operation_checked form).next_pc liveT startedT straight, same.pc], ?_⟩
    intro r member
    have other : r ≠ .rax := by
      simp only [ctrCopyRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [regsS r other, regsT r other]
    exact same.values r member
  have checked : checkPublicFragment ctrCopyRegisters rest = true := by cases w <;> decide +kernel
  have shape : copyInstructions w = load :: rest := by cases w <;> rfl
  rw [shape] at left right ⊢
  obtain ⟨tail, out⟩ := public_fragment ready checked left right
  exact ⟨by rw [observations, observations, addresses, same.pc, tail], out⟩

set_option maxRecDepth 8192 in
private theorem copy_step_public (base : Val) (w : CopyWidth) {s t : Cpu} (same : PublicRegisters ctrCopyRegisters s t)
    (liveS : s.ms = none) (liveT : t.ms = none) (pc : s.rip = ctrXorPC base (ctrCopyGuardOffset w))
    (enough : w.bytes ≤ ctrCopyCount s) (targets : CtrCopyTargets base w) :
    ctrCopyStepEvents w s = ctrCopyStepEvents w t := by
  have pcT := same.pc.symm.trans pc
  have enoughT : w.bytes ≤ ctrCopyCount t := by
    unfold ctrCopyCount at *
    rwa [← same.values .rcx (by simp [ctrCopyRegisters])]
  have left := (ctr_copy_guard_effect base w s liveS pc targets.done).2.2.1
  have right := (ctr_copy_guard_effect base w t liveT pcT targets.done).2.2.1
  have guard := copy_guard_public w same.pc left right
  have next := copy_guard_registers base w same liveS liveT pc targets
  have bodyS := (copy_effect w (execute (ctrCopyGuard w) s) left).2.1
  have bodyT := (copy_effect w (execute (ctrCopyGuard w) t) right).2.1
  obtain ⟨body, ready⟩ := copy_body_public w next left right bodyS bodyT
  have latchS := (ctr_copy_step_effect base w s liveS pc enough targets).live
  have latchT := (ctr_copy_step_effect base w t liveT pcT enoughT targets).live
  have latch : observations (ctrCopyLatch w) (execute (copyInstructions w) (execute (ctrCopyGuard w) s)) =
      observations (ctrCopyLatch w) (execute (copyInstructions w) (execute (ctrCopyGuard w) t)) := by
    cases w
    · exact public_final_instruction_of_live (known := []) (ops := (ctrCopyLatch .word).take 4) ⟨ready.pc, by simp⟩
        (by decide +kernel) (by simpa only [ctrCopyStep] using latchS) (by simpa only [ctrCopyStep] using latchT) (fun _ => rfl)
    · exact public_final_instruction_of_live (known := []) (ops := (ctrCopyLatch .byte).take 4) ⟨ready.pc, by simp⟩
        (by decide +kernel) (by simpa only [ctrCopyStep] using latchS) (by simpa only [ctrCopyStep] using latchT) (fun _ => rfl)
  exact congrArg₂ List.append (congrArg₂ List.append guard body) latch

set_option maxRecDepth 8192 in
private theorem copy_loop_public (base : Val) (w : CopyWidth) (n : Nat) {s t : Cpu}
    (same : PublicRegisters ctrCopyRegisters s t) (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = ctrXorPC base (ctrCopyGuardOffset w)) (enough : w.bytes * n ≤ ctrCopyCount s)
    (targets : CtrCopyTargets base w) :
    ctrCopyLoopEvents w n s = ctrCopyLoopEvents w n t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ] at enough
    have fits : w.bytes ≤ ctrCopyCount s := by omega
    have fitsT : w.bytes ≤ ctrCopyCount t := by
      unfold ctrCopyCount at *
      rwa [← same.values .rcx (by simp [ctrCopyRegisters])]
    have resultS := ctr_copy_step_effect base w s liveS pc fits targets
    have resultT := ctr_copy_step_effect base w t liveT (same.pc.symm.trans pc) fitsT targets
    have tailRoom : w.bytes * n ≤ ctrCopyCount (ctrCopyStep w s) := by rw [resultS.count]; omega
    exact congrArg₂ List.append (copy_step_public base w same liveS liveT pc fits targets)
      (ih (copy_result_public base w w.bytes same resultS resultT) resultS.live resultT.live resultS.pc tailRoom)

set_option maxRecDepth 8192 in
theorem ctr_copy_public_trace (base : Val) {s t : Cpu} (same : PublicRegisters ctrCopyRegisters s t)
    (pc : s.rip = ctrXorPC base 0x93) (liveS : s.ms = none) (liveT : t.ms = none)
    (apartS : CopySeparation s (ctrCopyCount s)) (apartT : CopySeparation t (ctrCopyCount t))
    (word : CtrCopyTargets base .word) (byte : CtrCopyTargets base .byte) :
    ctrCopyEvents s = ctrCopyEvents t := by
  let count := ctrCopyCount s
  let words := count / 8
  let bytes := count % 8
  have eqCount : ctrCopyCount s = ctrCopyCount t := congrArg BitVec.toNat (same.values .rcx (by simp [ctrCopyRegisters]))
  have wordFit : 8 * words ≤ ctrCopyCount s := by dsimp only [words, count]; omega
  have wordFitT : 8 * words ≤ ctrCopyCount t := eqCount ▸ wordFit
  have fits : CopyWidth.word.bytes * words ≤ ctrCopyCount s := wordFit
  have fitsT : CopyWidth.word.bytes * words ≤ ctrCopyCount t := wordFitT
  have forWords (u : Cpu) (room : 8 * words ≤ ctrCopyCount u) (a : CopySeparation u (ctrCopyCount u)) :
      CopySeparation u (8 * words) :=
    ⟨fun i hi j hj => a.source i (by omega) j (by omega), fun i hi j hj => a.stream i (by omega) j (by omega)⟩
  have wordsTrace := copy_loop_public base .word words same liveS liveT pc fits word
  have ranS := ctr_copy_loop_effect base .word words s liveS pc fits (forWords s wordFit apartS) word
  have ranT := ctr_copy_loop_effect base .word words t liveT (same.pc.symm.trans pc) fitsT (forWords t wordFitT apartT) word
  have wordState := copy_result_public base .word (8 * words) same ranS ranT
  have guardS := ctr_copy_guard_effect base .word (ctrCopyLoop .word words s) ranS.live ranS.pc word.done
  have guardT := ctr_copy_guard_effect base .word (ctrCopyLoop .word words t) ranT.live ranT.pc word.done
  have guard := copy_guard_public .word wordState.pc guardS.2.2.1 guardT.2.2.1
  have tailState := copy_guard_registers base .word wordState ranS.live ranT.live ranS.pc word
  let tailS := execute (ctrCopyGuard .word) (ctrCopyLoop .word words s)
  let tailT := execute (ctrCopyGuard .word) (ctrCopyLoop .word words t)
  have rest (u : Cpu) (input : ctrCopyCount u = count) (progress : CtrCopyResult base .word (8 * words) u (ctrCopyLoop .word words u)) :
      ctrCopyCount (ctrCopyLoop .word words u) = bytes := by
    rw [progress.count, input]
    dsimp only [words, bytes]
    omega
  have restS := rest s rfl ranS
  have restT := rest t eqCount.symm ranT
  have atTailS : tailS.rip = ctrXorPC base 0xb7 := by
    rw [show tailS.rip = _ from guardS.2.2.2]
    change ctrXorPC base (if ctrCopyCount (ctrCopyLoop .word words s) < 8 then 0xb7 else 0x99) = _
    rw [restS, if_pos (Nat.mod_lt _ (by decide))]
  have countS : ctrCopyCount tailS = bytes := by unfold ctrCopyCount; rw [show tailS.regs = _ from guardS.1]; exact restS
  have countT : ctrCopyCount tailT = bytes := by unfold ctrCopyCount; rw [show tailT.regs = _ from guardT.1]; exact restT
  have bytesTrace := copy_loop_public base .byte bytes tailState guardS.2.2.1 guardT.2.2.1 atTailS
    (by change 1 * bytes ≤ ctrCopyCount tailS; rw [countS, Nat.one_mul]) byte
  have forBytes (u : Cpu) (ready : Cpu) (input : ctrCopyCount u = count)
      (progress : CtrCopyResult base .word (8 * words) u (ctrCopyLoop .word words u))
      (regs : ready.regs = (ctrCopyLoop .word words u).regs) (a : CopySeparation u (ctrCopyCount u)) :
      CopySeparation ready (CopyWidth.byte.bytes * bytes) := by
    have source : copySource ready = atByte (copySource u) (8 * words) := by unfold copySource; rw [regs]; exact progress.source
    have stream : copyStream ready = atByte (copyStream u) (8 * words) := by unfold copyStream; rw [regs]; exact progress.stream
    have target : copyTarget ready = atByte (copyTarget u) (8 * words) := by unfold copyTarget; rw [regs]; exact progress.target
    have fits : 8 * words + bytes = ctrCopyCount u := by rw [input]; dsimp only [words, bytes]; omega
    constructor
    · intro i hi j hj
      rw [source, target, atByte_add, atByte_add]
      exact a.source _ (by change 1 * bytes > i at hi; omega) _ (by change 1 * bytes > j at hj; omega)
    · intro i hi j hj
      rw [stream, target, atByte_add, atByte_add]
      exact a.stream _ (by change 1 * bytes > i at hi; omega) _ (by change 1 * bytes > j at hj; omega)
  have byteS := ctr_copy_loop_effect base .byte bytes tailS guardS.2.2.1 atTailS (by rw [countS]; simp [CopyWidth.bytes])
    (forBytes s tailS rfl ranS guardS.1 apartS) byte
  have byteT := ctr_copy_loop_effect base .byte bytes tailT guardT.2.2.1 (tailState.pc.symm.trans atTailS)
    (by rw [countT]; simp [CopyWidth.bytes]) (forBytes t tailT eqCount.symm ranT guardT.1 apartT) byte
  have finish := copy_guard_public .byte (byteS.pc.trans byteT.pc.symm)
    (ctr_copy_guard_effect base .byte _ byteS.live byteS.pc byte.done).2.2.1
    (ctr_copy_guard_effect base .byte _ byteT.live byteT.pc byte.done).2.2.1
  simp only [ctrCopyEvents, ctrCopyBytes, ctrCopyTail, ctrCopyWords, ← eqCount]
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append wordsTrace guard) bytesTrace) finish

end Crypto.AES128CTR.X86_64
