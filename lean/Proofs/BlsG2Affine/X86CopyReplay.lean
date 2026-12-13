import Proofs.BlsG2Affine.X86CopyRounds
import Proofs.BlsFp2Inverse.X86Memory

namespace Crypto.BlsG2Affine.X86_64

variable [FeatureProfile]
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event byteView)
open Crypto.P256.ModAdd.X86_64 (DataGrants fragment_replay)
open Crypto.AES128CTR.X86_64 (observations)
open Crypto.BlsFp12Conjugate (copyWords copied_word)

set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsFp6Mul.X86_64 (address)

structure Setup (s t : Cpu) (i : Fin 2) : Prop where
  source : t.regs.get .rcx = s.regs.get .rsp
  dest : t.regs.get .rdx = s.regs.get .rbx + BitVec.ofNat 64 (96 * i.val)
  count : t.regs.get .r8 = 12#64
  memory : t.mem = s.mem
  pc : t.rip = s.rip + BitVec.ofNat 64 (((copySetup i).map Instr.len).sum)
  live : t.ms = none
  kept : ∀ r ∉ [GPR.rcx, .rdx, .r8], t.regs.get r = s.regs.get r

theorem setup_effect (s : Cpu) (i : Fin 2) (live : s.ms = none) :
    Setup s (execute (copySetup i) s) i := by
  fin_cases i <;>
    simp only [copySetup, address, execute, List.foldl_cons, List.foldl_nil] <;>
    rw [lea_reg _ .rcx .rsp _ _ live, lea_reg _ .rdx .rbx _ _ (by exact live),
      step_mov_reg_imm .d .r8 _ (by exact live)] <;>
    constructor <;>
    simp (config := {decide := true}) [Value.trunc, Value.writeView, Regs.get_set_same, Regs.get_set_ne,
      BitVec.add_assoc, live] <;>
    intro r hC hD hN <;>
    simp [Regs.get_set_ne, Ne.symm hC, Ne.symm hD, Ne.symm hN]

private theorem setup_grants (a : Authority) (s : Cpu) (i : Fin 2) :
    DataGrants a (copySetup i) s := by
  fin_cases i <;>
    refine ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩

private theorem setup_trace {s t : Cpu} (i : Fin 2) (pc : s.rip = t.rip) (sl : s.ms = none) (tl : t.ms = none) :
    observations (copySetup i) s = observations (copySetup i) t := by
  fin_cases i <;>
    simp only [copySetup, address, observations] <;>
    rw [lea_reg _ .rcx .rsp _ _ sl, lea_reg _ .rcx .rsp _ _ tl,
      lea_reg _ .rdx .rbx _ _ (by exact sl), lea_reg _ .rdx .rbx _ _ (by exact tl)] <;>
    simp (config := {decide := true}) [Crypto.AES128CTR.X86_64.ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, pc]

def copyEvents (s : Cpu) (i : Fin 2) : List Event :=
  observations (copySetup i) s ++ roundEvents (execute (copySetup i) s) 12

def copyDone (s : Cpu) (i : Fin 2) : Cpu := copyRounds (execute (copySetup i) s) 12

attribute [local irreducible] copyRounds roundEvents

structure Copied {base : Val} (c : Invocation base) (s t : Cpu) (i : Fin 2) : Prop where
  path : Path c.cpu c.authority s (copyEvents s i) t
  context : Context c.cpu t
  words : byteView t.mem = copyWords (byteView s.mem)
    ((Operand.output i).address (layout c.cpu)) ((Operand.temporary 0).address (layout c.cpu)) 12
  pc : t.rip = s.rip + BitVec.ofNat 64 (afterBytes ⟨.output i, .square (.temporary 0)⟩)
  live : t.ms = none
  kept : ∀ r ∉ [GPR.rax, .rcx, .rdx, .r8], t.regs.get r = s.regs.get r

theorem copied {base : Val} (c : Invocation base) (s : Cpu) (i : Fin 2)
    (pc : s.rip = c.cpu.rip + BitVec.ofNat 64 (copyStart i)) (live : s.ms = none)
    (ctx : Context c.cpu s) (sp : s.regs.get .rsp = (layout c.cpu).workBase)
    (rbx : s.regs.get .rbx = (layout c.cpu).outputBase) :
    Copied c s (copyDone s i) i := by
  let q := execute (copySetup i) s
  have setup := setup_effect s i live
  have src : q.regs.get .rcx = (Operand.temporary 0).address (layout c.cpu) := by
    rw [setup.source, sp]
    simp [Operand.address, Operand.offset, Operand.buffer, Layout.region]
  have dst : q.regs.get .rdx = (Operand.output i).address (layout c.cpu) := by
    rw [setup.dest, rbx]
    rfl
  have nextPc : q.rip = c.cpu.rip + BitVec.ofNat 64 (copyHead i) := by
    rw [setup.pc, pc, copyHead, BitVec.ofNat_add, BitVec.add_assoc]
  have nextCtx : Context c.cpu q := ctx.advance (c := c) (fun p _ => by rw [setup.memory])
  obtain ⟨ev, leading⟩ := fragment_replay (copy_setup_checked i) pc (ctx.mapped .wrapper)
    (c.codeRights .wrapper) (setup_grants c.authority s i) setup.live
  have forms := setup_forms i
  have first := wrapper_replay leading forms
  obtain ⟨walk, after⟩ := replay_rounds c i q nextPc src dst setup.count setup.live nextCtx 12 (by decide)
  have safe : canonical q.rip = true := by
    rw [nextPc]
    exact ((c.codeRights .wrapper).code (copyHead i) (copy_head_bound i)).1
  have flow := copy_rounds q setup.count setup.live safe
    (by rw [dst]; exact (Operand.output i).valid (valid_layout c))
    (by rw [src]; exact (Operand.temporary 0).valid (valid_layout c))
    (by rw [dst,src]; exact Operand.disjoint (valid_layout c) (by intro eq; cases eq)) 12 (by decide)
  refine ⟨?_, after, ?_, ?_, flow.live, ?_⟩
  · rw [copyEvents, ← observed first forms]
    exact .localSegment first walk
  · rw [copyDone, flow.memory, setup.memory, src, dst]
  · rw [copyDone, flow.pc, if_pos rfl, setup.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [copy_span]
  · intro r apart
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at apart
    exact (flow.kept r apart.1 apart.2.1 apart.2.2.1 apart.2.2.2).trans
      (setup.kept r (by simp [apart.2.1, apart.2.2.1, apart.2.2.2]))

theorem copy_length (s : Cpu) (i : Fin 2) : (copyEvents s i).length = 75 := by
  have obs_len (ops : List Instr) (cpu : Cpu) : (observations ops cpu).length = ops.length := by
    induction ops generalizing cpu with
    | nil => rfl
    | cons _ _ ih => simp [observations, ih]
  rw [copyEvents, List.length_append, obs_len, rounds_length]
  rfl

theorem copy_public {s t : Cpu} {l : Layout} (i : Fin 2) (pc : s.rip = t.rip)
    (sl : s.ms = none) (tl : t.ms = none) (sp : s.regs.get .rsp = l.workBase)
    (tp : t.regs.get .rsp = l.workBase) (sb : s.regs.get .rbx = l.outputBase)
    (tb : t.regs.get .rbx = l.outputBase) (valid : l.Valid)
    (safe : canonical (execute (copySetup i) s).rip = true) :
    copyEvents s i = copyEvents t i := by
  have setupL := setup_effect s i sl
  have setupR := setup_effect t i tl
  have a : (execute (copySetup i) s).regs.get .rcx = (Operand.temporary 0).address l := by
    simp [setupL.source, sp, Operand.address, Operand.buffer, Operand.offset, Layout.region]
  have b : (execute (copySetup i) s).regs.get .rdx = (Operand.output i).address l := by
    rw [setupL.dest, sb]; rfl
  rw [copyEvents, copyEvents, setup_trace i pc sl tl]
  congr 1
  apply rounds_public (by rw [setupL.pc, setupR.pc, pc]) (by rw [setupL.source, setupR.source, sp, tp])
    (by rw [setupL.dest, setupR.dest, sb, tb]) setupL.live setupR.live setupL.count setupR.count safe
  · rw [b]; exact (Operand.output i).valid valid
  · rw [a]; exact (Operand.temporary 0).valid valid
  · rw [b,a]; exact Operand.disjoint valid (by intro eq; cases eq)
  · decide

attribute [local irreducible] Crypto.BlsFp12Conjugate.copyWords

theorem copy_value {base : Val} {c : Invocation base} {s t : Cpu} {i : Fin 2}
    (result : Copied c s t i) :
    read (layout c.cpu) t.mem (.output i) = read (layout c.cpu) s.mem (.temporary 0) := by
  unfold read
  simp only [Crypto.BlsFp2Inverse.X86_64.limbs_view]
  let dst := (Operand.output i).address (layout c.cpu)
  let src := (Operand.temporary 0).address (layout c.cpu)
  let mem := byteView s.mem
  let out := copyWords mem dst src 12
  have word (j : Fin 12) :
      out.read64 (dst + BitVec.ofNat 64 (8*j.val)) =
        mem.read64 (src + BitVec.ofNat 64 (8*j.val)) :=
    copied_word mem dst src 12 j.val j.isLt (by decide)
  have zero : out.read64 dst = mem.read64 src := by
    simpa only [show BitVec.ofNat 64 (8 * (0 : Fin 12).val) = 0#64 from rfl, BitVec.add_zero] using word 0
  have w1 : out.read64 (dst + 8) = mem.read64 (src + 8) := word 1
  have w2 : out.read64 (dst + 16) = mem.read64 (src + 16) := word 2
  have w3 : out.read64 (dst + 24) = mem.read64 (src + 24) := word 3
  have w4 : out.read64 (dst + 32) = mem.read64 (src + 32) := word 4
  have w5 : out.read64 (dst + 40) = mem.read64 (src + 40) := word 5
  have w6 : out.read64 (dst + 48#64) = mem.read64 (src + 48#64) := word 6
  have w7 : out.read64 (dst + (48#64 + 8)) = mem.read64 (src + (48#64 + 8)) := word 7
  have w8 : out.read64 (dst + (48#64 + 16)) = mem.read64 (src + (48#64 + 16)) := word 8
  have w9 : out.read64 (dst + (48#64 + 24)) = mem.read64 (src + (48#64 + 24)) := word 9
  have w10 : out.read64 (dst + (48#64 + 32)) = mem.read64 (src + (48#64 + 32)) := word 10
  have w11 : out.read64 (dst + (48#64 + 40)) = mem.read64 (src + (48#64 + 40)) := word 11
  have first : Crypto.BlsFpNeg.ARM64.readWords out dst = Crypto.BlsFpNeg.ARM64.readWords mem src := by
    simp only [Crypto.BlsFpNeg.ARM64.readWords, zero, w1, w2, w3, w4, w5]
  have second : Crypto.BlsFpNeg.ARM64.readWords out (dst + 48#64) =
      Crypto.BlsFpNeg.ARM64.readWords mem (src + 48#64) := by
    simp only [Crypto.BlsFpNeg.ARM64.readWords, BitVec.add_assoc, w6, w7, w8, w9, w10, w11]
  rw [result.words]
  exact Prod.ext (congrArg Crypto.BlsFpNeg.Words.value first) (congrArg Crypto.BlsFpNeg.Words.value second)

end Crypto.BlsG2Affine.X86_64
