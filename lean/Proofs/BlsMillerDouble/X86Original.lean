import Proofs.BlsMillerDouble.X86Saved
import Proofs.BlsMiller.Original

set_option autoImplicit false
set_option maxRecDepth 20000
namespace Crypto.BlsMillerDouble.X86_64

open Crypto.BlsMiller (Space Extents Original)
open Crypto.ARM64.Imported (caller_outside_delta)

theorem Captured.original {s t : X86.Cpu} (cap : Captured s t) (e : Extents (locations s) 824) :
    Original (locations s) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView t.mem) := by
  have sp : Space (locations s) 824 := ⟨geometry s,e⟩
  apply sp.original
  intro p no
  have valid := (partition s).valid e
  have miss := mt ((partition s).inside e p) no
  rw [saves_exact] at valid miss
  have outside := caller_outside_delta _ valid p miss
  rw [cap.memory,← Crypto.HMACSHA256.X86_64.frame_saved_memory .entry]
  have h := Crypto.HMACSHA256.X86_64.frame_saved_outside .entry s p outside
  simp only [Crypto.X86_64.byteView,Arm64.Memory.ofFn,h]

#print axioms Captured.original

end Crypto.BlsMillerDouble.X86_64
