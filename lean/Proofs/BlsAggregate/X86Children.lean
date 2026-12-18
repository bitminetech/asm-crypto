import Proofs.BlsAggregate.X86Path

set_option maxRecDepth 24000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule Family)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)

open Crypto.X86_64.FieldReplay (Replay)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)


variable {fast : Bool} {base : Val} {a : Authority} {s m t : Cpu} {e f : List Event}

theorem weaken_replay {I : Type} {family : Family I} {small full : Authority} {s t : Cpu} {events}
    (fit : Subset small full) (walk : LinkedReplay family small s events t) :
    LinkedReplay family full s events t := by
  induction walk with
  | nil => exact .nil _
  | step live fetch form seen grants _ rest => exact .step live fetch form seen (permits_weaken fit grants) rest

theorem parser_run (z : BlsG2Uncompress.X86_64.Serial fast (Child.parse.receiver base) a s e t) :
    Path fast base a s e t :=
  .parse (weaken_replay (small := BlsG2Uncompress.X86_64.callerAuthority fast (Child.parse.receiver base) s a)
    ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩ z.run)

theorem addition_run [p : BlsG2Double.X86_64.FeatureProfile]
    {c : BlsG2Add.X86_64.Invocation (Child.add.receiver base)}
    (pc : c.cpu.rip = Child.add.receiver base)
    (fit : Subset c.authority a) (z : BlsG2Add.X86_64.Path c.cpu c.authority c.cpu e t) :
    Path p.accelerated base a c.cpu e t := by
  exact .add pc (z.weaken fit)

theorem affine_weaken [BlsG2Affine.X86_64.FeatureProfile] {anchor : Cpu} {small full : Authority} {s t : Cpu} {events}
    (fit : Subset small full) (run : BlsG2Affine.X86_64.Path anchor small s events t) : BlsG2Affine.X86_64.Path anchor full s events t := by
  have localRun {s t : Cpu} {ops trace} (walk : Replay Crypto.BlsG2Affine.X86_64.decoder
      Crypto.BlsG2Affine.x86Instructions anchor.rip small s ops trace t) :
      Replay Crypto.BlsG2Affine.X86_64.decoder Crypto.BlsG2Affine.x86Instructions anchor.rip full s ops trace t := by
    induction walk with
    | nil => exact .nil _
    | step live fetch form seen grants _ rest => exact .step live fetch form seen (permits_weaken fit grants) rest
  induction run with
  | nil => exact .nil _
  | localSegment first _ rest => exact .localSegment (localRun first) rest
  | call site off live fetch pc target grants _ rest => exact .call site off live fetch pc target (permits_weaken fit grants) rest
  | multiply atPC first _ rest => exact .multiply atPC (weaken_replay fit first) rest
  | square atPC first _ rest => exact .square atPC (weaken_replay fit first) rest
  | inverse first _ rest => exact .inverse (weaken_replay fit first) rest


section
open Crypto.BlsG2Compress.X86_64
local instance : BlsG2Affine.X86_64.FeatureProfile := ⟨false⟩

theorem encoding_run {c : Invocation (Child.compress.receiver base)}
    (fit : Subset c.authority a) (z : Serial c m t e f) :
    Path false base a c.cpu ((affineTrace (Child.compress.receiver base) c.cpu ++ e) ++ f) t := by
  have child : Subset (affineCall c).authority a :=
    ⟨fun p h => fit.read p h.1, fun p h => fit.write p h.1, fun p h => fit.exec p h.1⟩
  have eq : (affineCall c).cpu = affineEntry c.cpu := affine_invocation_cpu (affine_entry c)
  have core : Path false base a (affineCall c).cpu e m :=
    .affine rfl (affineCall c).pc (affine_weaken child z.affine)
  rw [eq] at core
  exact .join (.join (.compressHead rfl (weaken_replay fit (affine_prefix c))) core)
    (.leaf rfl (weaken_replay fit z.leaf))

end

section
open Crypto.BlsG2Compress.X86_64.ADX
local instance : BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

theorem encoding_runADX {c : Invocation (Child.compress.receiver base)}
    (fit : Subset c.authority a) (z : Serial c m t e f) :
    Path true base a c.cpu ((affineTrace (Child.compress.receiver base) c.cpu ++ e) ++ f) t := by
  have child : Subset (affineCall c).authority a :=
    ⟨fun p h => fit.read p h.1, fun p h => fit.write p h.1, fun p h => fit.exec p h.1⟩
  have eq : (affineCall c).cpu = affineEntry c.cpu := affine_invocation_cpu (affine_entry c)
  have core : Path true base a (affineCall c).cpu e m :=
    .affineADX rfl (affineCall c).pc (affine_weaken child z.affine)
  rw [eq] at core
  exact .join (.join (.compressHeadADX rfl (weaken_replay fit (affine_prefix c))) core)
    (.leafADX rfl (weaken_replay fit z.leaf))

end

#print axioms weaken_replay
#print axioms parser_run
#print axioms addition_run
#print axioms affine_weaken
#print axioms encoding_run
#print axioms encoding_runADX

end Crypto.BlsAggregate.X86_64
