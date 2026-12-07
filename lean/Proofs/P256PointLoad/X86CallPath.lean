import Proofs.P256PointLoad.X86FramePath
import Proofs.P256PointLoad.OtherCallEntry

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted dataEvents data_grants_of_events)
open Crypto.X86_64.FieldReplay (Replay loaded decodeAt fetch fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 22000
set_option maxHeartbeats 10000000

private theorem all_sites : ∀ i : Fin 9, checkPath (argumentOffset i) (callArguments i) = true ∧
    branchOffset i + 5 ≤ byteLength frameImage ∧ branchOffset i < 2 ^ 64 := by decide +kernel

theorem no_data (i : Fin 9) (s : Cpu) : dataEvents (callArguments i) s = some [] := by
  have choices : ∀ j : Fin 9, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by
    decide +kernel
  rcases choices i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def callEvent (i : Fin 9) (s : Cpu) : Event :=
  (s.rip, callInstruction i, [⟨true, s.regs.get .rsp - 8#64, 8⟩])

theorem arguments_path {base : Val} {authority : Authority} {s : Cpu} (i : Fin 9)
    (site : s.rip = base + BitVec.ofNat 64 (argumentOffset i)) (live : s.ms = none)
    (code : loaded frameImage base s) (entry : CodeAuthority frameImage base authority) :
    ∃ events, Replay decodeChunk frameImage base authority s (callArguments i) events (execute (callArguments i) s) :=
  path_replay (all_sites i).1 site code entry (data_grants_of_events (no_data i s) (by simp))
    (prepare_arguments i s live).live

theorem call_fetch {base : Val} {authority : Authority} {s : Cpu} (i : Fin 9)
    (site : s.rip = base + BitVec.ofNat 64 (branchOffset i)) (code : loaded frameImage base s)
    (entry : CodeAuthority frameImage base authority)
    (link : DataPermitted authority ⟨true, s.regs.get .rsp - 8#64, 8⟩) :
    fetch decodeChunk frameImage base s = some (callInstruction i) ∧
      PermittedAccesses authority s (callInstruction i) (callEvent i s).2.2 := by
  have decoded : decodeAt decodeChunk frameImage (branchOffset i) = some (callInstruction i) := branch_link i
  have bounds := (all_sites i).2
  refine ⟨fetch_loaded code site bounds.2 decoded, ?_, ?_⟩
  · intro p member
    obtain ⟨k, small, rfl⟩ := member
    change k < 5 at small
    rw [site, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.code _ (by omega)
  · intro event member
    change event ∈ [⟨true, s.regs.get .rsp - 8#64, 8⟩] at member
    exact (List.mem_singleton.mp member).symm ▸ link

end Crypto.P256.PointLoad.X86_64
