import Proofs.BlsAggregate.X86Compress
import Proofs.BlsAggregate.X86Status
import Proofs.BlsAggregate.Post

set_option maxRecDepth 19000
set_option maxHeartbeats 2500000
namespace Crypto.BlsAggregate.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature BlsError)

structure Exit (o t : Cpu) : Prop where
  pc : t.rip = o.rip + 438#64
  stack : t.regs.get .rsp = (layoutAt o).low
  live : t.ms = none
  result : BeforeRestore (layoutAt o) (output o) (entries o) (byteView o.mem) (savedMemory o) (byteView t.mem) (t.regs.get .rax)

variable {o s : Cpu} {k : BLSSignature} {tail : Signatures} {p : G2} {err : BlsError}

theorem Captured.empty_pc (r : Captured o s) (nil : entries o = []) :
    s.rip = o.rip + 426#64 := by
  have count : (header o).count = 0 := by
    have eq : (entries o).length = (header o).count := Header.count_eq _ _
    rw [nil] at eq
    exact eq.symm
  rw [r.pc,if_pos count]

theorem empty_exit (v : Placed o) (r : Captured o s) (nil : entries o = []) (target : canonical (s.rip + 12#64) = true) :
    Exit o (execute emptyList s) := by
  obtain ⟨status,stack,m,l,atPC⟩ := empty_effect s r.live target
  refine ⟨?_,stack.trans r.stack,l,?_⟩
  · rw [atPC,r.empty_pc nil,BitVec.add_assoc];rfl
  · rw [m,status,nil]
    rw [r.memory]
    exact empty_post v (saved_frame o v.good)

theorem invalid_exit (v : Placed o) (r : Rejected o s) (list : entries o = k::tail)
    (bad : loop G1.zero (k::tail) = .error err) :
    Exit o (execute invalidSignature s) := by
  obtain ⟨status,stack,m,l,atPC⟩ := invalid_effect s r.live
  refine ⟨?_,stack.trans r.stack,l,?_⟩
  · rw [atPC,r.pc,BitVec.add_assoc];rfl
  · rw [m,status,list]

    exact rejected_post v (saved_frame o v.good) r.stable bad

theorem success_exit (v : Placed o) (r : Encoded o p s) (list : entries o = k::tail)
    (ok : loop G1.zero (k::tail) = .ok p) (target : canonical (s.rip + 19#64) = true) :
    Exit o (execute success s) := by
  obtain ⟨status,stack,m,l,atPC⟩ := success_effect s r.live target
  refine ⟨?_,stack.trans r.stack,l,?_⟩
  · rw [atPC,r.pc,BitVec.add_assoc];rfl
  · rw [m,status,list]

    exact encoded_post v (saved_frame o v.good) ok r.bytes r.frame

#print axioms Captured.empty_pc
#print axioms empty_exit
#print axioms invalid_exit
#print axioms success_exit

end Crypto.BlsAggregate.X86_64
