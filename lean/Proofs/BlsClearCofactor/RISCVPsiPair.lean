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


open Crypto.BlsPsi.RISCV64
open Crypto.BlsFp6Mul.RISCV64 (view_register)
open Crypto.BlsPsi2 (readState)
variable {base : Addr} {entry other : CPU}

theorem psi_complete (c : Caller base) (w : Start entry c.cpu)
    (incl : Included (scope base c.cpu) (scopeAt entry)) {a u : CPU}
    {affineEvents coordinateEvents : Trace}
    (affine : Crypto.BlsG2Affine.RISCV64.Native (affineCall (clip c)) (affineCPU (clip c).cpu) affineEvents a)
    (coords : CoordinateRun (clip c) a u coordinateEvents) :
    Completed w .psi (trace (clip c).cpu affineEvents coordinateEvents u) := by
  obtain ⟨tail,serial⟩ := complete_tail coords.result
  have path : Native (clip c) (clip c).cpu (trace (clip c).cpu affineEvents coordinateEvents u) (finishedCPU (afterSelect u)) := by
    simpa only [trace,List.append_assoc] using Native.append (.wrapper (Context.initial (clip c)) (through_affine_setup (clip c)))
      (.append (.affine affine) (.append coords.path tail))
  obtain ⟨n,b,t,run,clipped,frame⟩ := psi_retire (c := c) entry w.ambient w.tick incl path path.borrowed w.live
  have values : readState (finishedCPU (afterSelect u)).mem (resultArea (clip c).cpu).base =
      readState t.mem (resultArea c.cpu).base := by
    rw [clipped]
    simp only [readState, coordinate_view]
    rfl
  have value : readState t.mem (resultArea c.cpu).base = BlsPsi.reference (originalPoint c.cpu) :=
    values.symm.trans (serial.point.trans (congrArg BlsPsi.reference (original_view _ _)))
  have regs (i : Reg) : t.reg i = (finishedCPU (afterSelect u)).reg i := by rw [clipped,view_register]
  have pc : t.pc = (finishedCPU (afterSelect u)).pc := by rw [clipped];rfl
  exact ⟨n,b,t,run,⟨pc.trans serial.ret,(regs _).trans serial.stack,
    fun i => (regs _).trans (serial.regs i)⟩,
    ⟨(regs _).trans serial.platform.1,(regs _).trans serial.platform.2⟩,
    value,fun p x y => frame p (fun h => h.elim y x)⟩

theorem psi_pair (c d : Caller base) (w : Start entry c.cpu) (v : Start other d.cpu)
    (l : Included (scope base c.cpu) (scopeAt entry))
    (r : Included (scope base d.cpu) (scopeAt other))
    (same : Public .psi c.cpu d.cpu) :
    ∃ e, e.length ≤ bound .psi ∧ Completed w .psi e ∧ Completed v .psi e := by
  have pub : SamePublic (clip c).cpu (clip d).cpu :=
    ⟨same.pc,same.stack,same.x,same.y (by decide),same.link⟩
  obtain ⟨a,b,events,limit,pc,pd,rc,rd⟩ := affine_pair (clip c) (clip d) pub
  have leftAffine := affine_returned pc rc
  have rightAffine := affine_returned pd rd
  obtain ⟨u,coordsC,runC⟩ := through_coordinates leftAffine rc
  obtain ⟨z,coordsD,runD⟩ := through_coordinates rightAffine rd
  have left := psi_complete c w l pc runC
  have right := psi_complete d v r pd runD
  have matching : trace (clip c).cpu events coordsC u = trace (clip d).cpu events coordsD z := by
    rw [trace,trace,affine_setup_same pub,coordinate_run_public runC runD leftAffine rightAffine pub.2.1,
      complete_tail_public runC.result runD.result pub]
  rw [← matching] at right
  have number : (trace (clip c).cpu events coordsC u).length ≤ instructionBound := by
    simp only [trace,instructionBound,List.length_append]
    have h := affine_prefix_bound (clip c).cpu
    have b := coordinates_bound runC
    have t := tail_bound u
    omega
  exact ⟨_,number,left,right⟩

#print axioms psi_pair

end Crypto.BlsClearCofactor.RISCV64
