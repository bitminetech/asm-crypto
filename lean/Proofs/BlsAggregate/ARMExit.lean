import Proofs.BlsAggregate.ARMCompress
import Proofs.BlsAggregate.ARMStatus
import Proofs.BlsAggregate.Post

set_option maxRecDepth 19000
set_option maxHeartbeats 2500000
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature BlsError)

structure Exit (o t : State) : Prop where
  pc : t.pc = o.pc + 276#64
  stack : t.sp = (layoutAt o).low
  live : t.status = .Running
  result : BeforeRestore (layoutAt o) (output o) (entries o) o.mem (savedMemory o) t.mem (t.readReg64 .x0)

variable {o s : State} {k : BLSSignature} {tail : Signatures} {p : G2} {err : BlsError}

theorem Captured.empty_pc (r : Captured o s) (nil : entries o = []) :
    s.pc = o.pc + 264#64 := by
  have count : (header o).count = 0 := by
    have eq : (entries o).length = (header o).count := Header.count_eq _ _
    rw [nil] at eq
    exact eq.symm
  rw [r.pc,if_pos count]

theorem empty_exit (v : Placed o) (r : Captured o s) (nil : entries o = []) (live : o.status = .Running) :
    Exit o (runDecoded emptyList s) := by
  obtain ⟨status,stack,m,l,atPC⟩ := empty_effect s
  refine ⟨?_,stack.trans r.stack,l.trans (r.live.trans live),?_⟩
  · rw [atPC,r.empty_pc nil,BitVec.add_assoc];rfl
  · rw [m,status,nil]
    rw [r.memory]
    exact empty_post v (saved_frame o v.good)

theorem invalid_exit (v : Placed o) (r : Rejected o s) (list : entries o = k::tail)
    (bad : loop G1.zero (k::tail) = .error err) :
    Exit o (runDecoded invalidSignature s) := by
  obtain ⟨status,stack,m,l,atPC⟩ := invalid_effect s
  refine ⟨?_,stack.trans r.stack,l.trans r.live,?_⟩
  · rw [atPC,r.pc,BitVec.add_assoc];rfl
  · rw [m,status,list]

    exact rejected_post v (saved_frame o v.good) r.stable bad

theorem success_exit (v : Placed o) (r : Encoded o p s) (list : entries o = k::tail)
    (ok : loop G1.zero (k::tail) = .ok p) :
    Exit o (runDecoded success s) := by
  obtain ⟨status,stack,m,l,atPC⟩ := success_effect s
  refine ⟨?_,stack.trans r.stack,l.trans r.live,?_⟩
  · rw [atPC,r.pc,BitVec.add_assoc];rfl
  · rw [m,status,list]

    exact encoded_post v (saved_frame o v.good) ok r.bytes r.frame

#print axioms Captured.empty_pc
#print axioms empty_exit
#print axioms invalid_exit
#print axioms success_exit

end Crypto.BlsAggregate.ARM64
