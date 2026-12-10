import Proofs.BlsG1Uncompress.X86WrapperFamily
import Proofs.BlsG1Uncompress.X86CheckedFragments

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (Replay loaded decodeAt fetch_loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

theorem replay_linked {base : Val} {rights : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Crypto.X86_64.Event}
    (run : Replay decodeChunk x86Instructions base rights s ops events t) :
    LinkedReplay (wrapperFamily base) rights s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step (r := ()) live fetched (.localInstruction form) observed grants ih

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem halfword_decode : decodeAt decodeChunk x86Instructions 0x46 = some scanHalfword := by decide +kernel

theorem halfword_linked {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0x46#64) (image : loaded x86Instructions base s)
    (live : s.ms = none)
    (grants : PermittedAccesses rights s scanHalfword [⟨false, s.regs.get .rbx + 2#64, 2⟩]) :
    LinkedReplay (wrapperFamily base) rights s
      [(s.rip, scanHalfword, [⟨false, s.regs.get .rbx + 2#64, 2⟩])] (step scanHalfword s) := by
  have fetched := fetch_loaded image pc (by decide : 0x46 < 2 ^ 64) halfword_decode
  exact .step (r := ()) live fetched .halfword (halfword_observation s) grants (.nil _)

end Crypto.BlsG1Uncompress.X86_64
