import Proofs.BlsFp12CyclotomicPow.X86Square
import Proofs.BlsFp12CyclotomicPow.X86Multiply
import Proofs.BlsFp12CyclotomicPow.X86Running
import Proofs.BlsFp12CyclotomicSquareStandard.X86Paired
import Proofs.BlsFp12MulStandard.X86Paired
set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp12Mul (values element fromFp12 toFp12)
open Crypto.BlsFp12CyclotomicPow.ARM64 (values_canonical values_recover)
open EthLib.Cryptography.Bls (Fp12)


open Crypto.BlsFp12Conjugate (slices_disjoint)
open Crypto.BlsFp6Mul.X86_64 (restriction_subset)

def Child.src : Child → Cpu → Region
  | .square => resultRegion
  | .multiply => scratch

def Child.dst : Child → Cpu → Region
  | .square => scratch
  | .multiply => resultRegion

structure CallResult (start s out : Cpu) (kind : Child) (i : Fin 64) (value : Fp12) : Prop where
  state : Running start out
  pc : out.rip = start.rip + BitVec.ofNat 64 kind.resume
  count : out.regs.get .r13 = BitVec.ofNat 64 i.val
  result : values (byteView out.mem) (kind.dst start).base = fromFp12 value

def Child.squareMode : Child → Bool
  | .square => true
  | .multiply => false

def Child.apply (kind : Child) (a b : Fp12) : Fp12 :=
  match kind with
  | .square => a.cyclotomicSquare
  | .multiply => a * b


structure BeforeCall (start s : Cpu) (k : Child) (i : Fin 64) (a : Fp12) : Prop where
  state : Running start s
  pc : s.rip = start.rip + BitVec.ofNat 64 k.argOffset
  count : s.regs.get .r13 = BitVec.ofNat 64 i.val
  value : values (byteView s.mem) (k.src start).base = fromFp12 a

structure Prepared (start child : Cpu) (kind : Child) (i : Fin 64) (a : Fp12) : Prop where
  ctx : Context start child
  facts : ChildContext start child
  loc : child.rip = kind.image.address start
  continuation : child.mem.readSize .q (callLink start).base = start.rip + BitVec.ofNat 64 kind.resume
  operand : child.regs.get .rdi = (kind.src start).base
  arg : child.regs.get .rsi = (if kind.squareMode then scratch start else baseRegion start).base
  dst : kind = .multiply → child.regs.get .rdx = (resultRegion start).base
  value : values (byteView child.mem) (kind.src start).base = fromFp12 a
  result : child.regs.get .rbx = (resultRegion start).base
  basePtr : child.regs.get .rbp = (baseRegion start).base
  word : child.regs.get .r12 = exponent start
  count : child.regs.get .r13 = BitVec.ofNat 64 i.val

def callTrace (start s : Cpu) (k : Child) :=
  observations k.arguments s ++ [(start.rip + BitVec.ofNat 64 k.offset,k.site,[⟨true,(callLink start).base,8⟩])]

theorem prepare {base : Val} (c : Invocation base) {s : Cpu} {kind : Child} {i : Fin 64} {a : Fp12}
    (h : BeforeCall c.cpu s kind i a) :
    ∃ child, Path c.cpu c.authority s (callTrace c.cpu s kind) child ∧ Prepared c.cpu child kind i a := by
  have ready := h.state
  have pc := h.pc
  let args := execute kind.arguments s
  have sem : ArgsEffect s args kind.squareMode := by
    cases kind
    · exact square_effect s ready.live
    · exact multiply_effect s ready.live
  have perm : Grants c.authority kind.arguments s := by
    cases kind <;> first | exact square_grants _ _ | exact multiply_grants _ _
  have code : scalarCheck kind.argOffset kind.arguments = true := by
    cases kind
    · exact scalarFragments.2.1
    · exact scalarFragments.2.2.1
  have argRun := scalar_observations code pc perm sem.live (ready.context.placed c)
  have target : args.rip = c.cpu.rip + BitVec.ofNat 64 kind.offset :=
    sem.pc.trans (by
      rw [pc, BitVec.add_assoc]
      cases kind <;> rfl)
  have argCtx := ready.context.of_mem_eq sem.mem

  obtain ⟨launched, act⟩ := launch c args kind argCtx sem.live (sem.stack.trans ready.pointers.stack) target
  let child := step kind.site args
  have keep (j : Fin 6) := (act.saved j).trans (sem.saved j)
  have sp := ready.pointers.stack.trans (scratch_addr c.cpu).symm
  refine ⟨child,?_,act.context,act.facts,act.loc,act.continuation,
    act.first.trans (sem.dst.trans ?_),act.second.trans (sem.src.trans ?_),?_,?_,
    (keep 0).trans ready.pointers.output,(keep 1).trans ready.pointers.operand,(keep 2).trans ready.pointers.word,
    (keep 3).trans h.count⟩
  · rw [target] at launched
    exact .wrapper argRun launched
  · cases kind
    · exact ready.pointers.output
    · exact sp
  · cases kind
    · exact sp
    · exact ready.pointers.operand
  · intro hmul
    exact act.right.trans ((sem.rhs (by rw [hmul]; rfl)).trans ready.pointers.output)
  · have dis : (callLink c.cpu).Disjoint (BlsFp12Mul.whole (kind.src c.cpu).base) := by
      cases kind
      · exact fun p h => c.stackResult p ⟨linkInside c p h.1,h.2⟩
      · exact slices_disjoint _ 2920 8 2928 576 c.stackValid (by change 2920 + 8 ≤ 2928; decide)
          (by change 2928 + 576 ≤ 3560; decide) (by decide) (by decide)
    have good : (BlsFp12Mul.whole (kind.src c.cpu).base).Valid := by
      cases kind
      · exact c.resultValid
      · exact scratch_valid c
    exact (callKeepsValues c act.push _ good dis).trans (by rw [sem.mem]; exact h.value)

theorem return_child {base : Val} (c : Invocation base) {s child out : Cpu} {k : Child} {i : Fin 64} {a v : Fp12}
    (h : Prepared c.cpu child k i a)
    (ret : out.rip = child.mem.readSize .q (child.regs.get .rsp))
    (sp : out.regs.get .rsp = child.regs.get .rsp + 8#64)
    (saved : ∀ j : Fin 6, out.regs.get (savedReg j) = child.regs.get (savedReg j)) (live : out.ms = none)
    (frame : ∀ p, ¬(stack c.cpu).Contains p → ¬(resultRegion c.cpu).Contains p → out.mem.read p = child.mem.read p)
    (keep : ∀ p, (savedArea c.cpu).Contains p → out.mem.read p = child.mem.read p)
    (value : values (byteView out.mem) (k.dst c.cpu).base = fromFp12 v) : CallResult c.cpu s out k i v := by
  rw [h.facts.sp] at ret
  refine ⟨⟨h.ctx.keep frame keep,live,(saved 0).trans h.result,(saved 1).trans h.basePtr,
    (saved 2).trans h.word,?_⟩,ret.trans h.continuation,(saved 3).trans h.count,value⟩
  rw [sp,h.facts.sp,call_link_addr]
  bv_omega

end Crypto.BlsFp12CyclotomicPow.X86_64
