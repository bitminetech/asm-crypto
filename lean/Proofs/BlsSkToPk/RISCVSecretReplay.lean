import Proofs.BlsSkToPk.RISCVSecretSegments

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Images Loaded Replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsSecretKey.RISCV64 (instructions entry_effect serial validKey validModulus Path)

set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

theorem embed_secret {entry s : CPU} {ok : Bool} {a b c : List (List Access)}
    (pc : s.pc = secretBase entry.pc)
    (code : Loaded (imagesAt entry) s.mem)
    (exec : CodeGrants instructions (secretBase entry.pc) s)
    (linked : validModulus s) (valid : ok = true ↔ validKey s)
    (path : Path (secretBase entry.pc) s ok a b c) :
    Replay (imagesAt entry) s (a ++ b ++ c)
      (Crypto.Poly1305.RISCV64.execute (BlsSecretKey.RISCV64.path ok) s) := by
  obtain ⟨x,y,z,w⟩ := secret_fragments entry
  have first := secret_segment x (by simpa using pc) code exec path.entry
  have second := secret_segment y (by rw [(entry_effect s).1,pc])
    (first.keeps_code code) (by exact ⟨exec.align,by rw [(entry_effect s).2.2]; exact exec.executable⟩) path.comparison
  have exit := (serial s linked ok valid).branchTarget
  have both := first.append second
  have keep := both.keeps_code code
  have rights : CodeGrants instructions (secretBase entry.pc) (Crypto.Poly1305.RISCV64.execute BlsSecretKey.RISCV64.prefixCode s) :=
    ⟨exec.align,by rw [(BlsSecretKey.RISCV64.decision s linked).memory]; exact exec.executable⟩
  apply both.append
  cases ok
  · apply secret_segment w _ keep rights path.delivery
    simpa only [Bool.false_eq_true,if_false,pc] using exit
  · apply secret_segment z _ keep rights path.delivery
    simpa only [if_true,pc] using exit

end Crypto.BlsSkToPk.RISCV64
