import Proofs.AES128CTR.X86CtrCopyControl

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20 (XorWrites atByte atByte_add)
open Crypto.ChaCha20.X86_64 (CopyWidth execute)
open Crypto.ARM64.Imported (address_reconstruct)

def ctrCopyCount (s : Cpu) : Nat := (s.regs.get .rcx).toNat

def ctrCopyStep (w : CopyWidth) (s : Cpu) : Cpu :=
  execute (ctrCopyLatch w) (execute (copyInstructions w) (execute (ctrCopyGuard w) s))

def ctrCopyKeeps (r : GPR) : Prop :=
  r ≠ .rax ∧ r ≠ .rcx ∧ r ≠ .rbp ∧ r ≠ .r12 ∧ r ≠ .rdx

structure CtrCopyTargets (base : Val) (w : CopyWidth) : Prop where
  enter : canonical (ctrXorPC base (ctrCopyGuardOffset w)) = true
  done : canonical (ctrXorPC base (ctrCopyExitOffset w)) = true

structure CtrCopyResult (base : Val) (w : CopyWidth) (n : Nat) (s out : Cpu) : Prop where
  writes : XorWrites (copySource s) (copyStream s) (copyTarget s) n (byteView s.mem) (byteView out.mem)
  source : copySource out = atByte (copySource s) n
  target : copyTarget out = atByte (copyTarget s) n
  stream : copyStream out = atByte (copyStream s) n
  count : ctrCopyCount out = ctrCopyCount s - n
  registers : ∀ r, ctrCopyKeeps r → out.regs.get r = s.regs.get r
  live : out.ms = none
  pc : out.rip = ctrXorPC base (ctrCopyGuardOffset w)

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 650000 in
theorem ctr_copy_step_effect (base : Val) (w : CopyWidth) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = ctrXorPC base (ctrCopyGuardOffset w)) (admitWidth : w.bytes ≤ ctrCopyCount s)
    (targets : CtrCopyTargets base w) : CtrCopyResult base w w.bytes s (ctrCopyStep w s) := by
  let ready := execute (ctrCopyGuard w) s
  let copied := execute (copyInstructions w) ready
  let out := execute (ctrCopyLatch w) copied
  let bytes := BitVec.ofNat 64 w.bytes
  obtain ⟨readyRegs, readyMem, readyLive, readyPC⟩ := ctr_copy_guard_effect base w s live pc targets.done
  have admitted : ready.rip = ctrXorPC base (ctrCopyBodyOffset w) := by
    have enough : ¬ (s.regs.get .rcx).toNat < w.bytes := Nat.not_lt_of_le admitWidth
    rw [show ready.rip = _ from readyPC, if_neg enough]
  obtain ⟨mem, liveAfter, nextPC, _, _, _, _, _, _, preserve⟩ := copy_effect w ready readyLive
  have atLatch : copied.rip = ctrXorPC base (ctrCopyLatchOffset w) := by
    rw [show copied.rip = _ from nextPC, admitted]
    cases w
    · exact ctr_pc_plus base 0x99 12
    · exact ctr_pc_plus base 0xc0 11
  obtain ⟨regs, memory, running, branch⟩ := ctr_copy_latch_effect base w copied liveAfter atLatch targets.enter
  have kept (r : GPR) (outside : r ≠ .rax) : copied.regs.get r = s.regs.get r :=
    (preserve r outside).trans (congrArg (fun rs : Regs => rs.get r) readyRegs)
  have sufficient : bytes ≤ s.regs.get .rcx := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cases w <;> decide)]
    exact admitWidth
  change CtrCopyResult base w w.bytes s out
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, running, branch⟩
  · have source : copySource ready = copySource s := by unfold copySource; rw [readyRegs]
    have stream : copyStream ready = copyStream s := by unfold copyStream; rw [readyRegs]
    have target : copyTarget ready = copyTarget s := by unfold copyTarget; rw [readyRegs]
    have writes := copy_memory_writes w ready
    rw [source, stream, target, show ready.mem = s.mem from readyMem] at writes
    rw [show out.mem = copied.mem from memory, show copied.mem = _ from mem]
    exact writes
  · change out.regs.get .rbp = _
    rw [show out.regs = _ from regs]
    simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same, kept .rbp (by decide), atByte, copySource]
  · change out.regs.get .r12 = _
    rw [show out.regs = _ from regs]
    simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same, kept .r12 (by decide), atByte, copyTarget]
  · change out.regs.get .rsp + out.regs.get .rdx = _
    rw [show out.regs = _ from regs]
    simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same, kept .rsp (by decide), kept .rdx (by decide),
      atByte, copyStream, BitVec.add_assoc]
  · unfold ctrCopyCount
    rw [show out.regs = _ from regs, Regs.get_set_same, kept .rcx (by decide), BitVec.toNat_sub_of_le sufficient,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cases w <;> decide)]
  · intro r keep
    rcases keep with ⟨a, c, b, t, d⟩
    rw [show out.regs = _ from regs, Regs.get_set_ne _ _ _ _ c.symm, Regs.get_set_ne _ _ _ _ d.symm,
      Regs.get_set_ne _ _ _ _ t.symm, Regs.get_set_ne _ _ _ _ b.symm]
    exact kept r a

def ctrCopyLoop (w : CopyWidth) : Nat → Cpu → Cpu
  | 0, s => s
  | n + 1, s => ctrCopyLoop w n (ctrCopyStep w s)

structure CopySeparation (s : Cpu) (size : Nat) : Prop where
  source : ∀ i < size, ∀ j < size, atByte (copySource s) i ≠ atByte (copyTarget s) j
  stream : ∀ i < size, ∀ j < size, atByte (copyStream s) i ≠ atByte (copyTarget s) j

private theorem outside_copy (p dest : Val) (width : Nat) (disjoint : ∀ j < width, p ≠ atByte dest j) :
    width ≤ (p - dest).toNat := by
  by_contra! close
  exact disjoint _ close (address_reconstruct dest p).symm

attribute [local irreducible] ctrCopyStep

set_option maxRecDepth 8192 in
theorem ctr_copy_loop_effect (base : Val) (w : CopyWidth) (n : Nat) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = ctrXorPC base (ctrCopyGuardOffset w)) (enough : w.bytes * n ≤ ctrCopyCount s)
    (apart : CopySeparation s (w.bytes * n)) (targets : CtrCopyTargets base w) :
    CtrCopyResult base w (w.bytes * n) s (ctrCopyLoop w n s) := by
  induction n generalizing s with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, live, pc⟩ <;>
      simp [ctrCopyLoop, XorWrites, atByte]
  | succ n ih =>
    let next := ctrCopyStep w s
    have room : w.bytes ≤ ctrCopyCount s := by rw [Nat.mul_succ] at enough; omega
    have head := ctr_copy_step_effect base w s live pc room targets
    have tailRoom : w.bytes * n ≤ ctrCopyCount next := by
      rw [head.count]
      rw [Nat.mul_succ] at enough
      omega
    have separate : CopySeparation next (w.bytes * n) := by
      constructor
      · intro i hi j hj
        rw [head.source, head.target, atByte_add, atByte_add]
        apply apart.source <;> rw [Nat.mul_succ] <;> omega
      · intro i hi j hj
        rw [head.stream, head.target, atByte_add, atByte_add]
        apply apart.stream <;> rw [Nat.mul_succ] <;> omega
    have tail := ih next head.live head.pc tailRoom separate
    have later := tail.writes
    rw [head.source, head.stream, head.target] at later
    have total : w.bytes + w.bytes * n = w.bytes * (n + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    have fits : w.bytes + w.bytes * n ≤ 2 ^ 64 := by
      have limit : ctrCopyCount s < 2 ^ 64 := (s.regs.get .rcx).isLt
      omega
    have writes := head.writes.append later fits
      (fun i hi => outside_copy _ _ _ (fun j hj => apart.source _ (by omega) _ (by omega)))
      (fun i hi => outside_copy _ _ _ (fun j hj => apart.stream _ (by omega) _ (by omega)))
    rw [total] at writes
    change CtrCopyResult base w (w.bytes * (n + 1)) s (ctrCopyLoop w n next)
    refine ⟨writes, ?_, ?_, ?_, ?_, fun r keep => (tail.registers r keep).trans (head.registers r keep), tail.live, tail.pc⟩
    · rw [tail.source, head.source, atByte_add, total]
    · rw [tail.target, head.target, atByte_add, total]
    · rw [tail.stream, head.stream, atByte_add, total]
    · rw [tail.count, head.count, Nat.sub_sub, total]

def ctrCopyWords (s : Cpu) : Cpu := ctrCopyLoop .word (ctrCopyCount s / 8) s
def ctrCopyTail (s : Cpu) : Cpu := execute (ctrCopyGuard .word) (ctrCopyWords s)
def ctrCopyBytes (s : Cpu) : Cpu := ctrCopyLoop .byte (ctrCopyCount s % 8) (ctrCopyTail s)
def ctrCopyChunk (s : Cpu) : Cpu := execute (ctrCopyGuard .byte) (ctrCopyBytes s)

structure CtrChunkResult (base : Val) (s out : Cpu) : Prop where
  writes : XorWrites (copySource s) (copyStream s) (copyTarget s) (ctrCopyCount s) (byteView s.mem) (byteView out.mem)
  source : copySource out = atByte (copySource s) (ctrCopyCount s)
  target : copyTarget out = atByte (copyTarget s) (ctrCopyCount s)
  registers : ∀ r, ctrCopyKeeps r → out.regs.get r = s.regs.get r
  live : out.ms = none
  pc : out.rip = ctrXorPC base 0x2c

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem ctr_copy_chunk_effect (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = ctrXorPC base 0x93)
    (apart : CopySeparation s (ctrCopyCount s)) (word : CtrCopyTargets base .word) (byte : CtrCopyTargets base .byte) :
    CtrChunkResult base s (ctrCopyChunk s) := by
  let words := ctrCopyWords s
  let tail := ctrCopyTail s
  let bytes := ctrCopyBytes s
  let out := ctrCopyChunk s
  let count := ctrCopyCount s
  let full := 8 * (count / 8)
  let rest := count % 8
  have sum : full + rest = count := by dsimp [full, rest]; omega
  have within : full ≤ count := by omega
  have wordApart : CopySeparation s full :=
    ⟨fun i hi j hj => apart.source i (by omega) j (by omega), fun i hi j hj => apart.stream i (by omega) j (by omega)⟩
  have head : CtrCopyResult base .word full s words :=
    ctr_copy_loop_effect base .word (count / 8) s live pc within wordApart word
  have remainder : ctrCopyCount words = rest := by rw [head.count]; omega
  obtain ⟨regs, mem, tailLive, tailPC⟩ := ctr_copy_guard_effect base .word words head.live head.pc word.done
  have small : (words.regs.get .rcx).toNat < 8 := by
    change ctrCopyCount words < 8
    rw [remainder]
    exact Nat.mod_lt _ (by decide)
  have beginTail : tail.rip = ctrXorPC base 0xb7 := by
    rw [show tail.rip = _ from tailPC]
    simp only [CopyWidth.bytes, if_pos small, ctrCopyExitOffset]
  have tailRegs : tail.regs = words.regs := regs
  have tailMem : tail.mem = words.mem := mem
  have source : copySource tail = atByte (copySource s) full := by unfold copySource; rw [tailRegs]; exact head.source
  have stream : copyStream tail = atByte (copyStream s) full := by unfold copyStream; rw [tailRegs]; exact head.stream
  have target : copyTarget tail = atByte (copyTarget s) full := by unfold copyTarget; rw [tailRegs]; exact head.target
  have tailCount : ctrCopyCount tail = rest := by unfold ctrCopyCount; rw [tailRegs]; exact remainder
  have tailApart : CopySeparation tail rest := by
    constructor
    · intro i hi j hj
      rw [source, target, atByte_add, atByte_add]
      exact apart.source _ (by omega) _ (by omega)
    · intro i hi j hj
      rw [stream, target, atByte_add, atByte_add]
      exact apart.stream _ (by omega) _ (by omega)
  have finish : CtrCopyResult base .byte rest tail bytes := by
    have enough : CopyWidth.byte.bytes * rest ≤ ctrCopyCount tail := by simp [CopyWidth.bytes, tailCount]
    have separate : CopySeparation tail (CopyWidth.byte.bytes * rest) := by simpa [CopyWidth.bytes] using tailApart
    simpa only [CopyWidth.bytes, Nat.one_mul] using
      (ctr_copy_loop_effect base .byte rest tail tailLive beginTail enough separate byte)
  have empty : (bytes.regs.get .rcx).toNat < 1 := by
    change ctrCopyCount bytes < 1
    rw [finish.count, tailCount, Nat.sub_self]
    decide
  obtain ⟨endRegs, endMem, running, cursor⟩ := ctr_copy_guard_effect base .byte bytes finish.live finish.pc byte.done
  have afterRegs : out.regs = bytes.regs := endRegs
  have afterMem : out.mem = bytes.mem := endMem
  have latest := finish.writes
  rw [source, stream, target, tailMem] at latest
  have fits : full + rest ≤ 2 ^ 64 := by
    rw [sum]
    exact Nat.le_of_lt (s.regs.get .rcx).isLt
  have writes := head.writes.append latest fits
    (fun i hi => outside_copy _ _ _ (fun j hj => apart.source _ (by omega) _ (by omega)))
    (fun i hi => outside_copy _ _ _ (fun j hj => apart.stream _ (by omega) _ (by omega)))
  rw [sum] at writes
  change CtrChunkResult base s out
  refine ⟨?_, ?_, ?_, ?_, running, ?_⟩
  · rw [afterMem]
    exact writes
  · unfold copySource
    rw [afterRegs]
    change copySource bytes = _
    rw [finish.source, source, atByte_add, sum]
    rfl
  · unfold copyTarget
    rw [afterRegs]
    change copyTarget bytes = _
    rw [finish.target, target, atByte_add, sum]
    rfl
  · intro r keep
    rw [afterRegs]
    exact (finish.registers r keep).trans ((congrArg (fun rs : Regs => rs.get r) tailRegs).trans (head.registers r keep))
  · rw [show out.rip = _ from cursor]
    simp only [CopyWidth.bytes, if_pos empty, ctrCopyExitOffset]

end Crypto.AES128CTR.X86_64
