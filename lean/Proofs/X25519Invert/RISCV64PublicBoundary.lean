import Proofs.X25519Invert.RISCV64PublicLoop
import Proofs.X25519Invert.RISCV64Return

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)

theorem observations_append (a b : List Op) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.cons_append, observations, ih, execute, List.foldl_cons]

theorem entry_public {s t : CPU} (same : PublicFlow [0#5, 2#5, 10#5, 11#5] s t) :
    observations save s ++ observations initializeBody (execute save s) =
      observations save t ++ observations initializeBody (execute save t) := by
  have static : ((projectAll (save ++ initializeBody)).bind fun program => publicPath program [0#5, 2#5, 10#5, 11#5]) =
      some [18#5, 5#5, 19#5, 9#5, 2#5, 0#5, 10#5, 11#5] := by decide +kernel
  simpa only [observations_append] using (public_fragment same static).1

theorem finish_public {s t : CPU} (same : PublicFlow [2#5, 9#5] s t) :
    observations finish s = observations finish t := by
  have static : ((projectAll finish).bind fun program => publicPath program [2#5, 9#5]) = some [2#5, 9#5] := by
    decide +kernel
  exact (public_fragment same static).1

def restorePrefix : List Op := restore.take 14

theorem restore_public {s t : CPU} (same : PublicFlow [2#5] s t) :
    observations restore s = observations restore t := by
  have static : ((projectAll restorePrefix).bind fun program => publicPath program [2#5]) = some [2#5] := by
    decide +kernel
  have checked := public_fragment same static
  have split : restore = restorePrefix ++ [scalar .ret 2] := by decide +kernel
  rw [split, observations_append, observations_append, checked.1]
  change _ ++ [[Access.fetch (execute restorePrefix s).pc 2]] =
    _ ++ [[Access.fetch (execute restorePrefix t).pc 2]]
  rw [checked.2.pc]

end Crypto.X25519.Invert.RISCV64
