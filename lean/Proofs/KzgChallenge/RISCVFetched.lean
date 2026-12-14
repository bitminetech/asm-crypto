import Proofs.KzgChallenge.RISCVSetup
import Proofs.Poly1305.RISCV64Fragments

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.RISCV64 (Addr CPU Access MemorySchedule)
open Crypto.Poly1305.RISCV64 (Op CodeGrants DataGrants checkFragment fragment_replay loaded
  Replay execute SailScheduleFacts ScheduledExecution)
open Crypto.RISCV64.SailPort

def fragmentOps (image : Image) (f : Fragment) : List Op :=
  (decodeFragment image f).getD []

theorem checked_fragment (image : Image) (f : Fragment) :
    checkFragment image.chunks f.offset (fragmentOps image f) = true := by
  cases image <;> cases f <;> decide +kernel

theorem fetched_fragment (image : Image) (base : Addr) (f : Fragment) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 f.offset) (code : loaded image.chunks base s)
    (grants : CodeGrants image.chunks base s) (data : DataGrants (fragmentOps image f) s) :
    ∃ events, Replay image.chunks base s (fragmentOps image f) events (execute (fragmentOps image f) s) :=
  fragment_replay (checked_fragment image f) pc code grants data

theorem positive_wrapper {image : Image} {base : Addr} {P : Addr → Prop}
    {env : MemorySchedule P} {tick : Nat} {s out : CPU} {code : List Op} {events : List (List Access)}
    (path : ScheduledExecution image.chunks base env tick s code events out)
    (facts : SailScheduleFacts image.chunks base env tick s code)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ actual, OpSchedule polyInstruction Op.width Op.step Op.accesses env tick m s events actual out ∧
      StateAgrees actual out ∧ SystemRegistersAgree m actual :=
  path.to_sail facts (wrapper_valid image) (sail_certificate image) board view

end Crypto.Kzg.Challenge.RISCV64
