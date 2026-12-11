import Proofs.BlsG1InSubgroup.X86WrapperCalls

namespace Crypto.BlsG1InSubgroup.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1InSubgroup.Image

def scalarSite (again : Bool) : Fin 12 := if again then 1 else 0

def scalarTarget (adx : Bool) : Int := if adx then x86ADXMulPointDelta else x86MulPointDelta

def scalarEntry (adx again : Bool) (s : Cpu) : Cpu :=
  step (callInstruction adx (scalarSite again)) (execute (scalarArgs again) s)

theorem scalar_sites (adx again : Bool) :
    callOffset adx (scalarSite again) = scalarCallOffset again ∧
    targetDelta adx (scalarSite again) = scalarTarget adx := by
  cases adx <;> cases again <;> decide +kernel

structure ScalarEntry (adx again : Bool) (base : Val) (s t : Cpu) : Prop where
  point : t.regs.get .rdi = if again then s.regs.get .rsp + 144#64 else s.regs.get .rbx
  scalar : t.regs.get .rsi = base + BitVec.ofInt 64 (if adx then x86ADXScalarDelta else x86ScalarDelta)
  output : t.regs.get .rdx = if again then s.regs.get .rsp else s.regs.get .rsp + 144#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  pc : t.rip = base + BitVec.ofInt 64 (scalarTarget adx)
  live : t.ms = none
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64)
    (base + BitVec.ofNat 64 (scalarCallOffset again) + 5#64)
  link : t.mem.readSize .q (t.regs.get .rsp) =
    base + BitVec.ofNat 64 (scalarCallOffset again) + 5#64

theorem scalar_entry (adx again : Bool) (base : Val) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (scalarSetupOffset again))
    (target : canonical (base + BitVec.ofInt 64 (scalarTarget adx)) = true) :
    ScalarEntry adx again base s (scalarEntry adx again s) := by
  have args := scalar_arguments again adx base s live pc
  obtain ⟨offset,delta⟩ := scalar_sites adx again
  unfold scalarEntry
  rw [call_effect adx (scalarSite again) base _ (by rw [offset]; exact args.pc)
    args.live (by rwa [delta])]
  constructor
  · rw [Regs.get_set_ne _ .rsp .rdi _ (by decide)]
    exact args.point
  · rw [Regs.get_set_ne _ .rsp .rsi _ (by decide)]
    exact args.scalar
  · rw [Regs.get_set_ne _ .rsp .rdx _ (by decide)]
    exact args.output
  · simp only [Regs.get_set_same, args.stack]
  · rw [delta]
  · exact args.live
  · rw [args.stack,args.pc,args.memory]
  · simp only [Regs.get_set_same, readSize_writeSize_q, args.pc]

theorem scalar_entry_chain (adx : Bool) (base : Val) (s t : Cpu)
    (first : ScalarEntry adx false base s (scalarEntry adx false s))
    (next : ScalarEntry adx true base t (scalarEntry adx true t))
    (stack : t.regs.get .rsp = s.regs.get .rsp) :
    (scalarEntry adx true t).regs.get .rdi = (scalarEntry adx false s).regs.get .rdx := by
  simp only [next.point,first.output,stack,if_true,Bool.false_eq_true,if_false]

#print axioms scalar_entry
#print axioms scalar_entry_chain

end Crypto.BlsG1InSubgroup.X86_64
