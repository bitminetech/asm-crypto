import Proofs.Ed25519PublicKey.X86PointControlReplay

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64 (MachineSeedPath MachineSeedCallView SeedCallPlacement seedCall machineSeedCall_replays)

def doubleDisplacement : Val := 1504#64 - 374#64
def addDisplacement : Val := 640#64 - 398#64

def mulDoubleReady (s : Cpu) := run mulDoubleArgs s
def mulDoubleEntry (s : Cpu) := step (seedCall doubleDisplacement) (mulDoubleReady s)
def mulDoubled (s : Cpu) := pointReturned .doubling (mulDoubleEntry s)
def mulAddReady (s : Cpu) := run mulAddArgs (mulDoubled s)
def mulAddEntry (s : Cpu) := step (seedCall addDisplacement) (mulAddReady s)
def mulAdded (s : Cpu) := pointReturned .addition (mulAddEntry s)

def selectPrefix (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => run mulSelectWord (selectPrefix s n)

def mulSelected (s : Cpu) := selectPrefix (mulMasked (mulAdded s)) 16
def mulRound (s : Cpu) := run mulLatchCode (mulSelected s)

structure MulRoundPlacement (base : Val) (authority : Authority) (s : Cpu) : Prop where
  doubleArgs : PointMulAccess base authority s mulDoubleArgs
  doubleCall : SeedCallPlacement pointMulImage base authority (mulDoubleReady s) 369 doubleDisplacement
  doubleCore : PointCorePlacement .doubling (base + 1504#64) authority (mulDoubleEntry s)
  addArgs : PointMulAccess base authority (mulDoubled s) mulAddArgs
  addCall : SeedCallPlacement pointMulImage base authority (mulAddReady s) 393 addDisplacement
  addCore : PointCorePlacement .addition (base + 640#64) authority (mulAddEntry s)
  mask : MulMaskAccess base authority (mulAdded s)
  select : ∀ i : Fin 16, PointMulAccess base authority (selectPrefix (mulMasked (mulAdded s)) i.val) mulSelectWord
  latch : PointMulAccess base authority (mulSelected s) mulLatchCode

structure MulRoundExecution (base : Val) (authority : Authority) (s : Cpu) : Prop where
  doubleArgs : PointMulPath base authority s (mulDoubleReady s)
  doubleCall : MachineSeedCallView pointDecode pointMulImage base authority (mulDoubleReady s)
    (mulDoubleEntry s) doubleDisplacement
  doubleCore : PointCoreExecution .doubling (base + 1504#64) authority (mulDoubleEntry s)
  addArgs : PointMulPath base authority (mulDoubled s) (mulAddReady s)
  addCall : MachineSeedCallView pointDecode pointMulImage base authority (mulAddReady s)
    (mulAddEntry s) addDisplacement
  addCore : PointCoreExecution .addition (base + 640#64) authority (mulAddEntry s)
  selection : PointMulPath base authority (mulAdded s) (mulRound s)

theorem selectPrefix_replays {base authority s} (place : ∀ i : Fin 16,
    PointMulAccess base authority (selectPrefix s i.val) mulSelectWord) (n : Nat) (bound : n ≤ 16) :
    PointMulPath base authority s (selectPrefix s n) := by
  induction n with
  | zero =>
    exact .fragment ⟨[], [], .nil _⟩
  | succ n ih =>
    exact .trans (ih (by omega)) (.fragment (MachineSeedPath.fragment (place ⟨n, by omega⟩)))

set_option maxRecDepth 8192 in
theorem mulRound_replays {base authority s} (place : MulRoundPlacement base authority s) :
    MulRoundExecution base authority s := by
  refine ⟨.fragment (MachineSeedPath.fragment place.doubleArgs), ?_,
    pointCore_replays .doubling _ _ _ place.doubleCore,
    .fragment (MachineSeedPath.fragment place.addArgs), ?_,
    pointCore_replays .addition _ _ _ place.addCore, ?_⟩
  · exact machineSeedCall_replays pointDecode pointMulImage base authority _ _ _ (by decide) pointMul_decodes.2.2.2.2.2.2.1 place.doubleCall
  · exact machineSeedCall_replays pointDecode pointMulImage base authority _ _ _ (by decide) pointMul_decodes.2.2.2.2.2.2.2.2.1 place.addCall
  · exact .trans (mulMask_replays place.mask)
      (.trans (selectPrefix_replays place.select 16 (by decide))
        (.fragment (MachineSeedPath.fragment place.latch)))

def mulSaved (s : Cpu) := run mulSave s
def mulPointerReady (s : Cpu) := run mulPointers (mulSaved s)
def mulBaseSaved (s : Cpu) := run mulBaseSnapshot (mulPointerReady s)
def mulNeutral (s : Cpu) := run neutralCode (mulBaseSaved s)
def mulEntered (s : Cpu) := run mulIndexCode (mulNeutral s)

def mulPrefix (s : Cpu) : Nat → Cpu
  | 0 => mulEntered s
  | n + 1 => mulRound (mulPrefix s n)

def mulFinished (s : Cpu) := mulPrefix s 256
def mulOutput (s : Cpu) := run mulOutputCode (mulFinished s)
def mulReturned (s : Cpu) := run mulRestore (mulOutput s)

structure PointMulPlacement (base : Val) (authority : Authority) (s : Cpu) : Prop where
  save : PointMulAccess base authority s mulSave
  pointers : PointMulAccess base authority (mulSaved s) mulPointers
  snapshot : PointMulAccess base authority (mulPointerReady s) mulBaseSnapshot
  neutral : PointMulAccess base authority (mulBaseSaved s) neutralCode
  index : PointMulAccess base authority (mulNeutral s) mulIndexCode
  round : ∀ i : Fin 256, MulRoundPlacement base authority (mulPrefix s i.val)
  output : PointMulAccess base authority (mulFinished s) mulOutputCode
  restore : PointMulAccess base authority (mulOutput s) mulRestore

structure PointMulExecution (base : Val) (authority : Authority) (s : Cpu) : Prop where
  entry : PointMulPath base authority s (mulEntered s)
  round : ∀ i : Fin 256, MulRoundExecution base authority (mulPrefix s i.val)
  ret : PointMulPath base authority (mulFinished s) (mulReturned s)

attribute [local irreducible] run mulPrefix

set_option maxRecDepth 8192 in
theorem pointMul_replays {base authority s} (place : PointMulPlacement base authority s) :
    PointMulExecution base authority s :=
  ⟨.trans (.fragment (MachineSeedPath.fragment place.save))
      (.trans (.fragment (MachineSeedPath.fragment place.pointers))
        (.trans (.fragment (MachineSeedPath.fragment place.snapshot))
          (.trans (.fragment (MachineSeedPath.fragment place.neutral))
            (.fragment (MachineSeedPath.fragment place.index))))),
    fun i => mulRound_replays (place.round i),
    .trans (.fragment (MachineSeedPath.fragment place.output)) (.fragment (MachineSeedPath.fragment place.restore))⟩

end Crypto.Ed25519.PublicKey.X86_64
