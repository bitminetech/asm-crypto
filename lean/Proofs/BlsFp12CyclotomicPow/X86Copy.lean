import Proofs.BlsFp12CyclotomicPow.X86Running
import Proofs.BlsFp12CyclotomicPow.X86Return
import Proofs.BlsFp12Conjugate.CopyMemory
import Proofs.X86_64.Memory64
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option autoImplicit false
namespace Crypto.BlsFp12CyclotomicPow.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event byteView byteView_read64 byteView_write64)
open Crypto.BlsFp12Conjugate (copiedRegion source_word copyWords)

def sourceReg (back : Bool) : GPR := if back then .rsp else .rbp
def width (back : Bool) : Nat := if back then 4 else 5
def loopAt (back : Bool) : Nat := if back then 0x27f else 0x233
def afterCopy (back : Bool) : Nat := if back then 0x293 else 0x248
def latchAt (back : Bool) : Nat := if back then 0x291 else 0x246
def delta (back : Bool) : Val := if back then -20#64 else -21#64
def ops (b : Bool) := copyBody (sourceReg b) (width b)
def latch (b : Bool) : Instr := ⟨.jcc .ne (delta b), 2⟩
theorem copy_check (b : Bool) :
    scalarCheck (loopAt b) (ops b) = true ∧
    decodeAt (latchAt b) = some (latch b) ∧
    scalarCheck (loopAt b - 2) [clear] = true := by cases b <;> decide +kernel

theorem body_effect (s : Cpu) (b : Bool) (live : s.ms = none) :
    let t := execute (ops b) s
    t.mem = s.mem.writeSize .q (s.regs.get .rbx + s.regs.get .rax)
        (s.mem.readSize .q (s.regs.get (sourceReg b) + s.regs.get .rax)) ∧
    t.rip = s.rip + BitVec.ofNat 64 (width b + 14) ∧ t.ms = none ∧
    t.regs.get .rax = s.regs.get .rax + 8#64 ∧
    (∀ r, r ≠ .rax → r ≠ .rcx → t.regs.get r = s.regs.get r) ∧
    t.flags.zf = decide (s.regs.get .rax + 8#64 = 576#64) := by
  simp only [ops, copyBody, execute, Crypto.KzgBitReversal.X86_64.immediate, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_mem .q .rcx _ live rfl, step_mov_mem_reg .q _ .rcx (by exact live) rfl,
    step_add_reg_op .q .rax false (.imm 8#64) (by exact live) rfl, step_cmp_reg_imm _ _ _ (by exact live)]
  simp (config := {decide := true}) [Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Value.writeView_q,
    Regs.get_set_ne, live, BitVec.add_assoc, BitVec.ofNat_add, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, Scale.toVal, Flags.addResult, Cpu.readOperand, Value.trunc_q]
  constructor
  · intro r h k
    simp [Regs.get_set_ne, h, k, Ne.symm h, Ne.symm k]
  · generalize s.regs.get .rax = a
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact (show ∀ v : BitVec 64, v + 8#64 - 576#64 = 0#64 ↔ v + 8#64 = 576#64 by intro v; bv_decide) a

def indexedTrace (b : Bool) (pc src dst i : Val) : List Event :=
  let q := pc + BitVec.ofNat 64 (width b)
  [(pc, ⟨.mov .q (.reg .rcx) (.mem {base := some (sourceReg b), index := some .rax}), width b⟩, [⟨false, src + i, 8⟩]),
   (q, ⟨.mov .q (.mem {base := some .rbx, index := some .rax}) (.reg .rcx), 4⟩, [⟨true,dst + i,8⟩]),
   (q + 4#64, Crypto.KzgBitReversal.X86_64.immediate .add .rax 8#64, []),
   (q + 8#64, ⟨.bin .cmp .q (.reg .rax) (.imm 576#64), 6⟩, [])]

theorem body_seen (s : Cpu) (b : Bool) (live : s.ms = none) :
    observations (ops b) s = indexedTrace b s.rip (s.regs.get (sourceReg b)) (s.regs.get .rbx) (s.regs.get .rax) := by
  simp only [ops, copyBody, observations, Crypto.KzgBitReversal.X86_64.immediate]
  rw [step_mov_reg_mem .q .rcx _ live rfl, step_mov_mem_reg .q _ .rcx (by exact live) rfl,
    step_add_reg_op .q .rax false (.imm 8#64) (by exact live) rfl]
  simp (config := {decide := true}) [indexedTrace, observed, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    Crypto.KzgBitReversal.X86_64.immediate, Ea.addr, Ea.offset, Scale.toVal, Regs.get_set_ne, BitVec.add_assoc]

theorem body_grants (s : Cpu) (b : Bool) (a : Authority) (live : s.ms = none)
    (read : ∀ j < 8, let p := s.regs.get (sourceReg b) + s.regs.get .rax + BitVec.ofNat 64 j
                     canonical p = true ∧ a.readable p)
    (write : ∀ j < 8, let p := s.regs.get .rbx + s.regs.get .rax + BitVec.ofNat 64 j
                      canonical p = true ∧ a.writable p) :
    Grants a (ops b) s := by
  unfold ops copyBody
  refine ⟨⟨[⟨false, s.regs.get (sourceReg b) + s.regs.get .rax, 8⟩], ?_, ?_⟩,
    ⟨[⟨true, s.regs.get .rbx + s.regs.get .rax, 8⟩], ?_, ?_⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · simp [observed, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Scale.toVal]
  · intro e h p hp
    obtain rfl := List.mem_singleton.mp h
    obtain ⟨j,hj,rfl⟩ := hp
    exact read j hj
  · rw [step_mov_reg_mem .q .rcx _ live rfl]
    simp (config := {decide := true}) [observed, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Scale.toVal, Regs.get_set_ne]
  · intro e h p hp
    obtain rfl := List.mem_singleton.mp h
    obtain ⟨j,hj,rfl⟩ := hp
    exact write j hj


variable [FeatureProfile]
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def copySrc (s : Cpu) (b : Bool) : Region := if b then scratch s else baseRegion s

def bodyTrace (s : Cpu) (b : Bool) (i : Nat) :=
  indexedTrace b (s.rip + BitVec.ofNat 64 (loopAt b)) (copySrc s b).base
    (resultRegion s).base (BitVec.ofNat 64 (8 * i)) ++
    [(s.rip + BitVec.ofNat 64 (latchAt b), latch b, [])]

theorem bodyTrace_length (s : Cpu) (b : Bool) (i : Nat) : (bodyTrace s b i).length = 5 := rfl

theorem src_valid {base : Val} (c : Invocation base) (b : Bool) :
    (copySrc c.cpu b).Valid := by cases b; exact c.baseValid; exact scratch_valid c

theorem src_disjoint {base : Val} (c : Invocation base) (b : Bool) :
    (resultRegion c.cpu).Disjoint (copySrc c.cpu b) := by
  cases b
  · exact c.resultBase
  · exact fun p h => c.stackResult p ⟨scratch_inside c p h.2, h.1⟩

theorem src_get {start s : Cpu} (h : Pointers start s) (b : Bool) :
    s.regs.get (sourceReg b) = (copySrc start b).base := by
  cases b
  · exact h.operand
  · exact h.stack.trans (scratch_addr start).symm

theorem index_done (i : Nat) (hi : i < 72) :
    decide (BitVec.ofNat 64 (8 * i) + 8#64 = 576#64) = decide (i + 1 = 72) := by
  have h : ∀ j : Fin 72, decide (BitVec.ofNat 64 (8 * j.val) + 8#64 = 576#64) =
    decide (j.val+1 = 72) := by decide +kernel
  exact h ⟨i,hi⟩

structure Copied (start s out : Cpu) (b : Bool) (i : Nat) : Prop where
  memory : byteView out.mem = copyWords (byteView s.mem) (resultRegion start).base (copySrc start b).base i
  pointers : Pointers start out
  live : out.ms = none
  count : out.regs.get .r13 = s.regs.get .r13
  index : out.regs.get .rax = BitVec.ofNat 64 (8 * i)
  pc : out.rip = start.rip + BitVec.ofNat 64 (if i = 72 then afterCopy b else loopAt b)

theorem next_word {base : Val} (c : Invocation base) (s mid : Cpu) (b : Bool) (i : Nat)
    (h : Copied c.cpu s mid b i) (hi : i < 72) (placed : Placed c.cpu mid c.authority) :
    ∃ out, LinkedReplay (wrapperFamily c.cpu.rip) c.authority mid (bodyTrace c.cpu b i) out ∧
      Copied c.cpu s out b (i + 1) := by
  let t := execute (ops b) mid
  obtain ⟨mem, rip, live, ix, kept, flag⟩ := body_effect mid b h.live
  have pc := h.pc
  rw [if_neg (by omega : i ≠ 72)] at pc
  have grants := body_grants mid b c.authority h.live (by
    intro j hj
    dsimp only
    rw [src_get h.pointers b, h.index, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hit := caller_region_contains_offset _ (src_valid c b) (8 * i+j)
      (by cases b <;> change 8 * i+j < 576 <;> omega)
    cases b
    · exact c.readBase _ hit
    · exact c.readStack _ (scratch_inside c _ hit)) (by
    intro j hj
    dsimp only
    rw [h.pointers.output, h.index, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.writeResult _ (caller_region_contains_offset _ c.resultValid _ (by change 8 * i+j < 576; omega)))
  have front := scalar_observations (copy_check b).1 pc grants live placed
  rw [body_seen _ _ h.live, pc, h.pointers.output, h.index, src_get h.pointers b] at front
  have branchPC : t.rip = c.cpu.rip + BitVec.ofNat 64 (latchAt b) := by
    unfold t
    rw [rip,pc,BitVec.add_assoc]
    cases b <;> rfl
  have tail := step_at (LinkedReplay.placed front placed) live branchPC
    (by cases b <;> decide) (by cases b <;> decide +kernel) (copy_check b).2.1
    (.branch .ne (delta b) 2 rfl) (show observed t (latch b) = some [] from rfl) (by simp)
  rw [branchPC] at tail
  refine ⟨_, front.append tail, ?_⟩
  change Copied c.cpu s (step ⟨.jcc .ne (delta b), 2⟩ t) b (i + 1)
  rw [step_jcc _ _ live (fun _ => by
    rw [branchPC,BitVec.add_assoc,BitVec.add_assoc]
    cases b
    · exact wrapper_canonical placed 0x233 (by decide +kernel)
    · exact wrapper_canonical placed 0x27f (by decide +kernel))]
  rw [h.index,index_done i hi] at flag
  have preserved : Pointers c.cpu t :=
    ⟨(kept .rbx (by decide) (by decide)).trans h.pointers.output,
     (kept .rbp (by decide) (by decide)).trans h.pointers.operand,
     (kept .r12 (by decide) (by decide)).trans h.pointers.word,
     (kept .rsp (by decide) (by decide)).trans h.pointers.stack⟩
  refine ⟨?_,⟨preserved.output,preserved.operand,preserved.word,preserved.stack⟩,live,(kept .r13 (by decide) (by decide)).trans h.count,?_,?_⟩
  · change byteView t.mem = _
    unfold t
    rw [mem, byteView_write64, byteView_read64, h.memory, h.index, h.pointers.output, src_get h.pointers b,
      source_word _ (resultRegion c.cpu).base (copySrc c.cpu b).base i i 72 c.resultValid (by cases b <;> exact src_valid c _) (.inr (by cases b <;> exact src_disjoint c _)) (Nat.le_refl _) hi]
    rfl
  · change t.regs.get .rax = _
    unfold t
    rw [ix,h.index,Nat.mul_succ,BitVec.ofNat_add]
  · unfold t at branchPC
    simp only [Cc.eval, flag, branchPC]
    by_cases last : i + 1 = 72 <;> cases b <;> simp [last, BitVec.add_assoc] <;> rfl


def loopTrace (s : Cpu) (b : Bool) (i : Nat) :=
  (List.range i).flatMap (bodyTrace s b)

def copyTrace (s : Cpu) (b : Bool) :=
  (s.rip + BitVec.ofNat 64 (loopAt b - 2), clear, []) :: loopTrace s b 72

theorem copyTrace_length (s : Cpu) (b : Bool) : (copyTrace s b).length = 361 := by
  have h (n : Nat) : (loopTrace s b n).length = 5*n := by
    induction n with
    | zero => rfl
    | succ i ih =>
      unfold loopTrace at *
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, bodyTrace_length, Nat.mul_succ]
  simp [copyTrace, h]

theorem copyTrace_public {s t : Cpu} (h : SamePublic s t) (b : Bool) :
    copyTrace s b = copyTrace t b := by
  have same : (copySrc s b).base = (copySrc t b).base := by
    cases b
    · exact h.operand
    · exact (scratch_addr s).trans ((congrArg (· - 632#64) h.stack).trans (scratch_addr t).symm)
  have body : bodyTrace s b = bodyTrace t b := by
    funext i
    unfold bodyTrace
    rw [same,h.pc,h.result]
  unfold copyTrace loopTrace
  rw [body,h.pc]

theorem copy_prefix {base : Val} (c : Invocation base) (s : Cpu) (ready : Running c.cpu s) (b : Bool)
    (pc : s.rip = c.cpu.rip + BitVec.ofNat 64 (loopAt b - 2)) (i : Nat) (hi : i ≤ 72) :
    ∃ out, LinkedReplay (wrapperFamily c.cpu.rip) c.authority s
      ((c.cpu.rip + BitVec.ofNat 64 (loopAt b - 2), clear, []) :: loopTrace c.cpu b i) out ∧
      Copied c.cpu s out b i := by
  induction i with
  | zero =>
    obtain ⟨mem,live,_,ix⟩ := clear_effect s ready.live
    have run := scalar_observations (copy_check b).2.2 pc
      ⟨⟨[],rfl,by simp⟩,trivial⟩ live (ready.context.placed c)
    change LinkedReplay _ _ _ [(s.rip,clear,[])] (step clear s) at run
    rw [pc] at run
    have keep (r : GPR) (hr : r ≠ .rax) : (step clear s).regs.get r = s.regs.get r := by
      simp [clear,Crypto.HMACSHA256.X86_64.xor_accumulator _ ready.live,
        Cpu.undefBit, Regs.get_set_ne, hr, Ne.symm hr]
    refine ⟨_,run,by constructor
                     · rw [mem]; rfl
                     · exact ⟨(keep .rbx (by decide)).trans ready.pointers.output,
                              (keep .rbp (by decide)).trans ready.pointers.operand,
                              (keep .r12 (by decide)).trans ready.pointers.word,
                              (keep .rsp (by decide)).trans ready.pointers.stack⟩
                     · exact live
                     · exact keep .r13 (by decide)
                     · exact ix
                     · simp only [clear,Crypto.HMACSHA256.X86_64.xor_accumulator _ ready.live,Cpu.undefBit,pc,BitVec.add_assoc]
                       cases b <;> rfl⟩
  | succ i ih =>
    obtain ⟨mid,run,h⟩ := ih (by omega)
    obtain ⟨out,last,final⟩ := next_word c s mid b i h hi (LinkedReplay.placed run (ready.context.placed c))
    refine ⟨out,?_,final⟩
    simpa only [loopTrace,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.cons_append] using run.append last

end Crypto.BlsFp12CyclotomicPow.X86_64
