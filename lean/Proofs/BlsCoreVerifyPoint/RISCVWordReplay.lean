import Proofs.BlsCoreVerifyPoint.RISCVWords

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper

open Crypto.BlsCoreVerifyPoint.Image
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations public_final_fetch)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)



def writeEvents (header : Bool) (pc dest : Addr) : List (List Access) :=
  if header then [[Access.fetch pc 2],[Access.fetch (pc+2#64) 4,Access.write dest .double]]
  else [[Access.fetch pc 4, Access.write dest .double]]

theorem write_events (header : Bool) (s : CPU) :
    observations (writeOp header) s = writeEvents header s.pc (writeDest header s) := by
  cases header
  · change [[Access.fetch s.pc 4,Access.write (s.reg 21#5 + 0#64) .double]] = _
    rw [BitVec.add_zero]; rfl
  · let u := (s.advance 2).put 5#5 2#64
    change [[Access.fetch s.pc 2],[Access.fetch (s.pc+2#64) 4,Access.write (u.reg 20#5 + 0#64) .double]] = _
    have h : u.reg 20#5 = s.reg 20#5 := by simp [u,Crypto.RISCV64.reg_put]
    rw [h,BitVec.add_zero]; rfl

theorem write_grants (header : Bool) (s : CPU)
    (write : (Access.write (writeDest header s) .double).permitted s.mem = true) :
    DataGrants (writeOp header) s := by
  cases header
  · refine ⟨?_, True.intro⟩
    change ((Access.write (s.reg 21#5 + 0#64) .double).permitted s.mem && true) = true
    simpa using write
  · refine ⟨rfl,?_,True.intro⟩
    let u := (s.advance 2).put 5#5 2#64
    change ((Access.write (u.reg 20#5 + 0#64) .double).permitted s.mem && true) = true
    have h : u.reg 20#5 = s.reg 20#5 := by simp [u,Crypto.RISCV64.reg_put]
    simpa [h] using write

theorem write_linked {base : Addr} (header : Bool) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (writeOffset header)) (image : CodeLoadedAt base s)
    (entry : CodeGrants riscvInstructions base s)
    (write : (Access.write (writeDest header s) .double).permitted s.mem = true) :
    Replay base s (writeEvents header s.pc (writeDest header s)) (updated header s) := by
  have path := fragment_replay (write_checked header) pc image entry (write_grants header s write)
  change Replay base s (observations (writeOp header) s) (execute (writeOp header) s) at path
  rw [write_events,write_effect] at path
  exact path

#print axioms write_events
#print axioms write_grants
#print axioms write_linked

end Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper
