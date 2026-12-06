import Proofs.Ed25519PublicKey.X86EncodeImages

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.SHA512Block.X86_64 (MachineSeedAccess MachineSeedPath MachineSeedCallView SeedCallPlacement seedCall machineSeedCall_replays)

abbrev PowerAccess := MachineSeedAccess pointDecode powerImage
abbrev PowerPath := PointLocalPath powerImage

def powerSquareDisplacement : Val := 368#64 - 116#64
def powerProductDisplacement : Val := 368#64 - 156#64

def powerSquareReady (s : Cpu) := run powerSquareArgs s
def powerSquareEntry (s : Cpu) := step (seedCall powerSquareDisplacement) (powerSquareReady s)
def powerSquared (s : Cpu) := execute (fieldOperations .mul) (powerSquareEntry s)

def powerProbeLoaded (s : Cpu) := run powerProbeLoad (powerSquared s)
def powerProbeShifted (s : Cpu) := step powerShift (powerProbeLoaded s)
def powerProbed (s : Cpu) := run powerProbeTest (powerProbeShifted s)

def powerProductReady (s : Cpu) := run powerProductArgs (powerProbed s)
def powerProductEntry (s : Cpu) := step (seedCall powerProductDisplacement) (powerProductReady s)
def powerProducted (s : Cpu) := execute (fieldOperations .mul) (powerProductEntry s)
abbrev takesProduct (base : Val) (s : Cpu) := (powerProbed s).rip = base + 138#64
def powerBeforeLatch (base : Val) (s : Cpu) :=
  if takesProduct base s then powerProducted s else powerProbed s
def powerRound (base : Val) (s : Cpu) := run powerLatchCode (powerBeforeLatch base s)

structure PowerRoundPlacement (base : Val) (authority : Authority) (s : Cpu) : Prop where
  squareArgs : PowerAccess base authority s powerSquareArgs
  squareCall : SeedCallPlacement powerImage base authority (powerSquareReady s) 111 powerSquareDisplacement
  square : FieldPlacement .mul (base + 368#64) authority (powerSquareEntry s)
  load : PowerAccess base authority (powerSquared s) powerProbeLoad
  shift : PointControlAccess powerImage base authority (powerProbeLoaded s) powerShift
  test : PowerAccess base authority (powerProbeShifted s) powerProbeTest
  productArgs : takesProduct base s → PowerAccess base authority (powerProbed s) powerProductArgs
  productCall : takesProduct base s →
    SeedCallPlacement powerImage base authority (powerProductReady s) 151 powerProductDisplacement
  product : takesProduct base s → FieldPlacement .mul (base + 368#64) authority (powerProductEntry s)
  latch : PowerAccess base authority (powerBeforeLatch base s) powerLatchCode

structure PowerRoundExecution (base : Val) (authority : Authority) (s : Cpu) : Prop where
  squareArgs : PowerPath base authority s (powerSquareReady s)
  squareCall : MachineSeedCallView pointDecode powerImage base authority (powerSquareReady s)
    (powerSquareEntry s) powerSquareDisplacement
  square : FieldPath .mul (base + 368#64) authority (powerSquareEntry s) (powerSquared s)
  probe : PowerPath base authority (powerSquared s) (powerProbed s)
  productArgs : takesProduct base s → PowerPath base authority (powerProbed s) (powerProductReady s)
  productCall : takesProduct base s → MachineSeedCallView pointDecode powerImage base authority (powerProductReady s)
    (powerProductEntry s) powerProductDisplacement
  product : takesProduct base s → FieldPath .mul (base + 368#64) authority (powerProductEntry s) (powerProducted s)
  latch : PowerPath base authority (powerBeforeLatch base s) (powerRound base s)

private theorem powerCalls :
    Crypto.X86_64.FieldReplay.decodeAt pointDecode powerImage 111 = some (seedCall powerSquareDisplacement) ∧
    Crypto.X86_64.FieldReplay.decodeAt pointDecode powerImage 151 = some (seedCall powerProductDisplacement) := by
  decide +kernel

attribute [local irreducible] execute run

set_option maxRecDepth 8192 in
theorem powerRound_replays {base authority s} (place : PowerRoundPlacement base authority s) :
    PowerRoundExecution base authority s :=
  ⟨.fragment (MachineSeedPath.fragment place.squareArgs),
    machineSeedCall_replays pointDecode powerImage base authority _ _ _ (by decide) powerCalls.1 place.squareCall,
    field_replays .mul _ _ _ place.square,
    .trans (.fragment (MachineSeedPath.fragment place.load))
      (.trans (.fromControl place.shift) (.fragment (MachineSeedPath.fragment place.test))),
    fun branch => .fragment (MachineSeedPath.fragment (place.productArgs branch)),
    fun branch => machineSeedCall_replays pointDecode powerImage base authority _ _ _ (by decide)
      powerCalls.2 (place.productCall branch),
    fun branch => field_replays .mul _ _ _ (place.product branch),
    .fragment (MachineSeedPath.fragment place.latch)⟩

def powerSaved (s : Cpu) := run powerSave s
def powerEntered (s : Cpu) := run powerSetup (powerSaved s)
def powerPrefix (base : Val) (s : Cpu) : Nat → Cpu
  | 0 => powerEntered s
  | n + 1 => powerRound base (powerPrefix base s n)
def powerFinished (base : Val) (s : Cpu) := powerPrefix base s 255
def powerOutput (base : Val) (s : Cpu) := run powerOutputCode (powerFinished base s)
def powerReturned (base : Val) (s : Cpu) := run powerNativeRestore (powerOutput base s)

private theorem powerNativeRestore_afterStatus (s : Cpu) :
    run powerNativeRestore s = run powerRestore (powerStatusReady s) := by
  simp only [powerNativeRestore, powerStatusReady, run, List.foldl_cons]

set_option maxRecDepth 8192 in
theorem powerReturned_afterStatus (base : Val) (s : Cpu) :
    powerReturned base s = run powerRestore (powerStatusReady (powerOutput base s)) :=
  powerNativeRestore_afterStatus (powerOutput base s)

structure PowerPlacement (base : Val) (authority : Authority) (s : Cpu) : Prop where
  save : PowerAccess base authority s powerSave
  setup : PowerAccess base authority (powerSaved s) powerSetup
  round : ∀ i : Fin 255, PowerRoundPlacement base authority (powerPrefix base s i.val)
  output : PowerAccess base authority (powerFinished base s) powerOutputCode
  restore : PowerAccess base authority (powerOutput base s) powerNativeRestore

structure PowerExecution (base : Val) (authority : Authority) (s : Cpu) : Prop where
  entry : PowerPath base authority s (powerEntered s)
  round : ∀ i : Fin 255, PowerRoundExecution base authority (powerPrefix base s i.val)
  ret : PowerPath base authority (powerFinished base s) (powerReturned base s)

attribute [local irreducible] powerPrefix

theorem power_replays {base authority s} (place : PowerPlacement base authority s) :
    PowerExecution base authority s :=
  ⟨.trans (.fragment (MachineSeedPath.fragment place.save)) (.fragment (MachineSeedPath.fragment place.setup)),
    fun i => powerRound_replays (place.round i),
    .trans (.fragment (MachineSeedPath.fragment place.output)) (.fragment (MachineSeedPath.fragment place.restore))⟩

end Crypto.Ed25519.PublicKey.X86_64
