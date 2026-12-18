import Proofs.BlsAggregate.X86Path

set_option maxRecDepth 24000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule Family)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)

open Crypto.X86_64.FieldReplay (ScheduledExecution)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)

theorem linked_schedule {I : Type} {family : Family I} {small full : Authority} {s t : Cpu} {events}
    {scope : BorrowScope} {env : Crypto.X86_64.Environment scope} {tick : Nat}
    (fit : Subset small full) (walk : LinkedSchedule family small env tick s events t) :
    LinkedSchedule family full env tick s events t := by
  induction walk with
  | nil => exact .nil _ _
  | step live fetch form seen grants _ rest => exact .step live fetch form seen (permits_weaken fit grants) rest

theorem affine_schedule [Crypto.BlsG2Affine.X86_64.FeatureProfile] {anchor : Cpu} {small full : Authority} {s t : Cpu} {events}
    {scope : BorrowScope} {env : Crypto.X86_64.Environment scope} {tick : Nat}
    (fit : Subset small full) (run : Crypto.BlsG2Affine.X86_64.ScheduledPath anchor small env tick s events t) :
    Crypto.BlsG2Affine.X86_64.ScheduledPath anchor full env tick s events t := by
  have localRun {tick : Nat} {s t : Cpu} {trace} (walk : ScheduledExecution
      Crypto.BlsG2Affine.X86_64.decoder Crypto.BlsG2Affine.x86Instructions anchor.rip small env tick s trace t) :
      ScheduledExecution Crypto.BlsG2Affine.X86_64.decoder Crypto.BlsG2Affine.x86Instructions
        anchor.rip full env tick s trace t := by
    induction walk with
    | nil => exact .nil _ _
    | step live fetch form seen grants _ rest => exact .step live fetch form seen (permits_weaken fit grants) rest
  induction run with
  | nil => exact .nil _ _
  | localSegment first _ rest => exact .localSegment (localRun first) rest
  | call site off live fetch pc target grants _ rest =>
    exact .call site off live fetch pc target (permits_weaken fit grants) rest
  | multiply atPC first _ rest => exact .multiply atPC (linked_schedule fit first) rest
  | square atPC first _ rest => exact .square atPC (linked_schedule fit first) rest
  | inverse first _ rest => exact .inverse (linked_schedule fit first) rest


theorem Scheduled.weaken {fast : Bool} {base : Val} {a b : Authority} {scope : BorrowScope}
    {env : Environment scope} {tick : Nat} {s t : Cpu} {e : List Event}
    (fit : Subset a b) (run : Scheduled fast base a env tick s e t) :
    Scheduled fast base b env tick s e t := by
  letI : BlsG2Double.X86_64.FeatureProfile := ⟨fast⟩
  induction run with
  | nil => exact .nil _ _
  | join _ _ l r => exact .join l r
  | parent walk => exact .parent (linked_schedule fit walk)
  | parse walk => exact .parse (linked_schedule fit walk)
  | add pc walk => exact .add pc (walk.weaken fit)
  | compressHead profile walk => exact .compressHead profile (linked_schedule fit walk)
  | leaf profile walk => exact .leaf profile (linked_schedule fit walk)
  | affine profile pc walk =>
    letI : BlsG2Affine.X86_64.FeatureProfile := ⟨false⟩
    exact .affine profile pc (affine_schedule fit walk)
  | compressHeadADX profile walk => exact .compressHeadADX profile (linked_schedule fit walk)
  | leafADX profile walk => exact .leafADX profile (linked_schedule fit walk)
  | affineADX profile pc walk =>
    letI : BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩
    exact .affineADX profile pc (affine_schedule fit walk)

#print axioms linked_schedule
#print axioms affine_schedule
#print axioms Scheduled.weaken

end Crypto.BlsAggregate.X86_64
