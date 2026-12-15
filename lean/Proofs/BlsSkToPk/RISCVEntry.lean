import Proofs.BlsSkToPk.RISCVSecretReplay
import Proofs.BlsSkToPk.Parsed

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Images Loaded Replay fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (observations observations_append execute DataGrants Op)
open Crypto.BlsSkToPk.Image (riscvInstructions)

set_option maxRecDepth 17000
set_option maxHeartbeats 4200000

theorem join_grants {ops tail : List Op} {s : CPU}
    (one : DataGrants ops s) (two : DataGrants tail (execute ops s)) :
    DataGrants (ops ++ tail) s := by
  induction ops generalizing s with
  | nil => exact two
  | cons x xs ih => exact ⟨one.1,ih one.2 two⟩

def launchTrace (s : CPU) := observations capture s ++ Child.secret.events (execute capture s)

theorem launch_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    launchTrace s = launchTrace t := by
  have cap : observations capture s = observations capture t := by
    rw [capture_bytes,observations_append,observations_append]
    exact capture_public pc sp
  rw [launchTrace,launchTrace,cap]
  have loc : (execute capture s).pc = (execute capture t).pc := by
    rw [(capture_effect s).pc,(capture_effect t).pc,pc]
  simp [Child.events,observations,Op.accesses,Crypto.BlsG1Mul.Standard.RISCV64.linkedCall,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,loc]

theorem launch_path (s : CPU) (code : Loaded (imagesAt s) s.mem)
    (rights : CodeGrants riscvInstructions s.pc s)
    (write : ∀ j : Fin 13, (Access.write (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * j.val))
      .double).permitted s.mem = true) :
    Replay (imagesAt s) s (launchTrace s) (launch s.pc s) := by
  have data : DataGrants capture s := by
    rw [capture_bytes]
    exact join_grants (save_grants s write) ⟨rfl,rfl,rfl,rfl,trivial⟩
  have head := fragment_replay (fragments s).1 (s := s) (by change s.pc = s.pc+0#64; simp) code rights data
  have eff := capture_effect s
  exact head.append (Child.secret.replay eff.pc (head.keeps_code code)
    ⟨rights.align,by simpa only [Arm64.Memory.canExec, Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm head.keeps_permissions] using rights.executable⟩)

end Crypto.BlsSkToPk.RISCV64
