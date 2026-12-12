import Proofs.Ed25519PointDecode.ARM64Platform
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation BorrowEnvironment observedAccessEvent)
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.HMACSHA256 (BorrowedNative)
open PointEncode (Encoding)
open EthLib.Base.ByteOrder (ofLE)

structure Call (base : BitVec 64) where
  start : FramedCPU
  scope : BorrowScope
  geometry : CallerGeometry base start.cpu
  owned : Ownership base scope start.cpu
  pc : start.cpu.pc = base
  live : start.cpu.status = .Running

structure SamePublic {base : BitVec 64} (a b : Call base) : Prop where
  stack : a.start.cpu.sp = b.start.cpu.sp
  input : a.start.cpu.readReg64 .x0 = b.start.cpu.readReg64 .x0
  output : a.start.cpu.readReg64 .x1 = b.start.cpu.readReg64 .x1
  link : a.start.cpu.readReg64 .lr = b.start.cpu.readReg64 .lr
  bytes : rawEncoding a.start.cpu = rawEncoding b.start.cpu

structure Result {base : BitVec 64} (c : Call base) (out : FramedCPU) : Prop where
  fpcr : out.fpcr = c.start.fpcr
  platform : platformState out.cpu = platformState c.start.cpu
  live : out.cpu.status = .Running
  pc : out.cpu.pc = c.start.cpu.readReg64 .lr
  stack : out.cpu.sp = c.start.cpu.sp
  restored : ∀ i : Fin 12, out.cpu.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val) =
    c.start.cpu.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val)
  status : out.cpu.readReg64 .x0 = if (decodeCalls (rawEncoding c.start.cpu)).isSome then 0#64 else 5#64
  point : ∀ x y z t, decodeCalls (rawEncoding c.start.cpu) = some (x, y, z, t) →
    fieldAt out.cpu (c.start.cpu.readReg64 .x1) = x ∧
    fieldAt out.cpu (c.start.cpu.readReg64 .x1 + 32#64) = y ∧
    fieldAt out.cpu (c.start.cpu.readReg64 .x1 + 64#64) = z ∧
    fieldAt out.cpu (c.start.cpu.readReg64 .x1 + 96#64) = t
  keeps : ∀ p, c.scope.protected p → ¬(storageArea c.start.cpu).Contains p →
    ((decodeCalls (rawEncoding c.start.cpu)).isNone ∨ ¬(callerOutput c.start.cpu).Contains p) →
    out.cpu.mem.cells p = c.start.cpu.mem.cells p
  reference : (decodeCalls (rawEncoding c.start.cpu)).map (fun p => (ofLE p.1, ofLE p.2.1)) =
    reference (rawEncoding c.start.cpu)

def Native {base : BitVec 64} (c : Call base) (env : BorrowEnvironment c.scope (fun _ => True))
    (events : List InstructionObservation) (out : FramedCPU) : Prop :=
  LinkedSchedule (imageAt base) env 0 c.start.cpu events out.cpu ∧ out.fpcr = c.start.fpcr

def specification : BorrowedNative where
  State := FramedCPU
  Event := InstructionObservation
  Call := Call
  Environment c := BorrowEnvironment c.scope (fun _ => True)
  Profile := fun _ => InstructionObservation → Nat
  scope c := c.scope
  accesses e := [observedAccessEvent e]
  environmentAccess env tick s := env.event tick s.cpu
  permittedEnvironment env tick s := env.accesses tick s.cpu trivial
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := Native
  costed := fun c env profile events out cost => Native c env events out ∧ cost = (events.map profile).sum
  samePublic := SamePublic

namespace crypto_ed25519_point_decode

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨out, events, run⟩ := c.geometry.decodeFromOriginal c.owned c.pc c.live env 0
    exact ⟨out, events, ⟨run.native, run.fpcr⟩, run.count,
      ⟨run.fpcr, scheduledPlatform run.native, run.live, run.pc, run.sp, run.restored,
        run.status, run.point, run.keeps, decodeCalls_value _⟩,
      fun e seen a member => (List.mem_singleton.mp member).symm ▸ run.owned e seen⟩
  · intro base c d envC envD same profile
    obtain ⟨outC, outD, events, runC, runD⟩ := c.geometry.pairedPublic d.geometry c.owned d.owned
      c.pc d.pc c.live d.live same.stack same.input same.output same.link same.bytes envC envD 0 0
    exact ⟨outC, outD, events, (events.map profile).sum,
      ⟨⟨runC.native, runC.fpcr⟩, rfl⟩, ⟨⟨runD.native, runD.fpcr⟩, rfl⟩⟩

end crypto_ed25519_point_decode
end Crypto.Ed25519.PointDecode.ARM64
