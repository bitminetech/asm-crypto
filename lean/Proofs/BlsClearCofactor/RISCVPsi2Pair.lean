import Proofs.BlsClearCofactor.RISCVOutcome

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsClearCofactor.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsClearCofactorImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)


open Crypto.BlsPsi2.RISCV64
open Crypto.BlsFp6Mul.RISCV64 (view_register)
open Crypto.BlsPsi2 (readState)
variable {base : Addr} {entry other : CPU}

theorem psi2_complete (c : Caller base) (w : Start entry c.cpu)
    (incl : Included (scope base c.cpu) (scopeAt entry)) {a u : CPU}
    {events : Trace}
    (path : AffineNative (affineCall (clip c)) (affineCPU (clip c).cpu) events a)
    (r : AffineResult (affineCall (clip c)) a) (o : Outer (clip c) a u) :
    Completed w .psi2 (fullTrace (clip c).cpu a u events) := by
  have serial := outer_serial path r o
  obtain ⟨n,b,t,run,clipped,frame⟩ := psi2_retire (c := c) entry w.ambient w.tick incl
    (full_native path r o) (full_accesses path r o) w.live
  have values : readState (finalCPU u).mem (pointArea (clip c).cpu).base =
      readState t.mem (pointArea c.cpu).base := by
    rw [clipped]
    simp only [readState, coordinate_view]
    rfl
  have value : readState t.mem (pointArea c.cpu).base = BlsPsi2.reference (originalPoint c.cpu) :=
    values.symm.trans (serial.point.trans (congrArg BlsPsi2.reference (original_view _ _)))
  have regs (i : Reg) : t.reg i = (finalCPU u).reg i := by rw [clipped,view_register]
  have pc : t.pc = (finalCPU u).pc := by rw [clipped];rfl
  exact ⟨n,b,t,run,⟨pc.trans serial.pc,(regs _).trans serial.sp,
    fun i => (regs _).trans (serial.regs i)⟩,
    ⟨(regs _).trans serial.platform.1,(regs _).trans serial.platform.2⟩,
    value,fun p x y => frame p (fun h => h.elim y x)⟩

theorem psi2_pair (c d : Caller base) (w : Start entry c.cpu) (v : Start other d.cpu)
    (l : Included (scope base c.cpu) (scopeAt entry))
    (r : Included (scope base d.cpu) (scopeAt other))
    (same : Public .psi2 c.cpu d.cpu) :
    ∃ e, e.length ≤ bound .psi2 ∧ Completed w .psi2 e ∧ Completed v .psi2 e := by
  have pub : SamePublic (clip c).cpu (clip d).cpu :=
    ⟨same.pc,same.stack,same.x,same.link⟩
  obtain ⟨a,b,events,limit,pc,pd,rc,rd⟩ := affine_pair (clip c) (clip d) pub
  obtain ⟨u,x⟩ := outer pc rc
  obtain ⟨z,y⟩ := outer pd rd
  have left := psi2_complete c w l pc rc x
  have right := psi2_complete d v r pd rd y
  have matching := full_trace_public rc rd x y pub events
  rw [← matching] at right
  exact ⟨_,full_bound (clip c).cpu a u events limit,left,right⟩

#print axioms psi2_pair

end Crypto.BlsClearCofactor.RISCV64
