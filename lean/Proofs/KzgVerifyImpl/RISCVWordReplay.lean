import Proofs.KzgVerifyImpl.RISCVWords

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.Kzg.VerifyImpl.RISCV64

open Crypto.KzgVerifyImpl.Image
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations public_final_fetch)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)



def writeEvents (pc dest : Addr) : List (List Access) :=
  [[Access.fetch pc 2],[Access.fetch (pc+2#64) 4,Access.write dest .double]]

theorem write_events (s : CPU) :
    observations writeOp s = writeEvents s.pc (writeDest s) := by
  · let u := (s.advance 2).put 5#5 2#64
    change [[Access.fetch s.pc 2],[Access.fetch (s.pc+2#64) 4,Access.write (u.reg 20#5 + 0#64) .double]] = _
    have h : u.reg 20#5 = s.reg 20#5 := by simp [u,Crypto.RISCV64.reg_put]
    rw [h,BitVec.add_zero]; rfl

theorem write_grants (s : CPU)
    (write : (Access.write (writeDest s) .double).permitted s.mem = true) :
    DataGrants writeOp s := by
  · refine ⟨rfl,?_,True.intro⟩
    let u := (s.advance 2).put 5#5 2#64
    change ((Access.write (u.reg 20#5 + 0#64) .double).permitted s.mem && true) = true
    have h : u.reg 20#5 = s.reg 20#5 := by simp [u,Crypto.RISCV64.reg_put]
    simpa [h] using write

theorem write_linked {base : Addr} (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 writeOffset) (image : CodeLoadedAt base s)
    (entry : CodeGrants riscvInstructions base s)
    (write : (Access.write (writeDest s) .double).permitted s.mem = true) :
    Replay base s (writeEvents s.pc (writeDest s)) (updated s) := by
  have path := fragment_replay write_checked pc image entry (write_grants s write)
  change Replay base s (observations writeOp s) (execute writeOp s) at path
  rw [write_events,write_effect] at path
  exact path

#print axioms write_events
#print axioms write_grants
#print axioms write_linked

end Crypto.Kzg.VerifyImpl.RISCV64
