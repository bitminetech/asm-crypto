import Proofs.KzgComputeCellsAndKzgProofs.X86Result
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
open EthLib.Cryptography.Kzg (TrustedSetup)
variable {st otherSetup : TrustedSetup}

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size k off : Nat}
    {c : Invocation rom profile base s size} {env : Environment c} {es : Trace}
    {d : Invocation rom profile base t size} {alt : Environment d}

theorem Public.begin (same : Public s t size) (c : Invocation rom profile base s size) (d : Invocation rom profile base t size) :
    opening s = opening t := by
  have work : s.regs.get .rdx = t.regs.get .rdx := congrArg Buffers.work same.areas
  rw [opening,opening,enter_trace _ c.live,enter_trace _ d.live,c.pc,d.pc,same.stack,work]

theorem Public.exit (same : Public s t size)
    (p : Checked c env k es u) (q : Checked d alt k es v)
    (left : Restoring st c u off) (right : Restoring otherSetup d v off) :
    ∃ events x y, Done st c env (k + 16) events x ∧ Done otherSetup d alt (k + 16) events y := by
  obtain ⟨fx,x,runx⟩ :=
    left.intact.finish c env es.length left.resume left.site left.pc
  obtain ⟨fy,y,runy⟩ :=
    right.intact.finish d alt es.length right.resume right.site right.pc
  have stack := left.resume.stack.trans ((congrArg (· - 56#64) same.stack).trans right.resume.stack.symm)
  have eq : fx = fy := runx.nativeTrace.trans
    ((Crypto.Kzg.FrPow.X86_64.return_public 8#64 left.resume.live right.resume.live
      (left.pc.trans right.pc.symm) stack).trans runy.nativeTrace.symm)
  subst fy
  exact ⟨_,x,y,left.complete p runx,right.complete q runy⟩

#print axioms Public.exit

end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
