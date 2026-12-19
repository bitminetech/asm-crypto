import Proofs.Secp256k1Sign.X86Blocks
import Proofs.Secp256k1Sign.X86Args
import Proofs.Secp256k1PointAffine.X86Arguments

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes)
open Crypto.P256.PointLoad.X86_64 (addressArgument moveArgument)
open Crypto.Secp256k1.PointAffine.X86_64 (withArgument move_state address_state)

open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

private theorem args_listed : ∀ j : Fin 9,
    (argsOffset j,argsFirst j,(args (scalarAt j)).length) ∈ blocks := by decide +kernel

theorem args_public (op : Scalar) {s t : Cpu} (pc : s.rip = t.rip)
    (vs : s.ms = none) (vt : t.ms = none) :
    parentTrace (args op) s = parentTrace (args op) t := by
  rcases op with ⟨left,_ | b,dst⟩
  all_goals simp (config := {decide := true}) [args,parentTrace,observes,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,moveArgument,addressArgument,X86.step,
    Cpu.stopped,vs,vt,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setRip,pc]

private theorem args_data (a : Crypto.Baseline.Authority) (op : Scalar) (s : Cpu) :
    ECDH.X86_64.DataGrants a (args op) s := by
  rcases op with ⟨left,_ | b,dst⟩ <;> exact
    ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem args_replay (j : Fin 9) {os base s a} (pc : s.rip = base + BitVec.ofNat 64 (argsOffset j))
    (code : BoundCode os base a s) (live : s.ms = none) :
    LinkedReplay (family os base) a s (parentTrace (args (scalarAt j)) s)
      (runOps (args (scalarAt j)) s) := by
  have h := block_checked os (args_listed j) (args_bytes os j).1
  exact fragment_replay h pc code.loaded code.rights (args_data a _ s) (args_effect _ s live).live

end Crypto.Secp256k1.Sign.X86_64
