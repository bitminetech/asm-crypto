import Proofs.Ed25519PointEncode.X86TailArguments
import Proofs.Ed25519PointEncode.X86PowerReplay

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64 (MachineSeedAccess MachineSeedCallView SeedCallPlacement
  seedDecode seedCall seedCallAccess machineSeedCall_replays)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.X86_64 (direct_call)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText fragment_keepsText observedDataGrants)

def FieldStage.offset : FieldStage → Nat
  | .multiplyX => 39
  | .multiplyY => 55
  | .freezeX => 72
  | .freezeY => 85

def FieldStage.callOffset : FieldStage → Nat
  | .multiplyX => 50
  | .multiplyY => 67
  | .freezeX => 80
  | .freezeY => 95

def FieldStage.targetOffset : FieldStage → Nat
  | .multiplyX | .multiplyY => multiplyOffset
  | .freezeX | .freezeY => freezeOffset

def FieldStage.displacement (stage : FieldStage) : Val :=
  BitVec.ofNat 64 stage.targetOffset - BitVec.ofNat 64 (stage.callOffset + 5)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem FieldStage.checkedArguments (stage : FieldStage) :
    checkedFragment seedDecode encodeImage stage.offset stage.arguments = true := by
  cases stage <;> decide +kernel

theorem FieldStage.grants (stage : FieldStage) (auth : Authority) (s : Cpu) :
    observedDataGrants auth stage.arguments s := by
  cases stage <;> simp [FieldStage.arguments, encodeXArgs, encodeYArgs, encodeFreezeXArgs, encodeFreezeYArgs,
    observedDataGrants, encoderMov, encoderLea, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem FieldStage.argumentPlacement (stage : FieldStage) {base : Val} {auth : Authority} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 stage.offset) (text : loaded encodeImage base s)
    (code : CodeAuthority encodeImage base auth) (live : s.ms = none) :
    MachineSeedAccess seedDecode encodeImage base auth s stage.arguments :=
  fragmentPlacement_fromText stage.checkedArguments pc text code (stage.grants auth s)
    (stage.argumentEffect s live).live

theorem FieldStage.callSite (stage : FieldStage) {base : Val} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 stage.offset) (live : s.ms = none) :
    (run stage.arguments s).rip = base + BitVec.ofNat 64 stage.callOffset := by
  rw [(stage.argumentEffect s live).pc, pc, BitVec.add_assoc]
  cases stage <;> rfl

def FieldStage.called (stage : FieldStage) (s : Cpu) : Cpu :=
  step (seedCall stage.displacement) (run stage.arguments s)

theorem FieldStage.callTarget (stage : FieldStage) {base : Val} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 stage.offset) (live : s.ms = none) :
    (run stage.arguments s).rip + 5#64 + stage.displacement =
      base + BitVec.ofNat 64 stage.targetOffset := by
  rw [stage.callSite pc live, BitVec.add_assoc, BitVec.add_assoc]
  cases stage <;> rfl

set_option maxRecDepth 12000 in
theorem FieldStage.callDecode (stage : FieldStage) :
    Crypto.X86_64.FieldReplay.decodeAt seedDecode encodeImage stage.callOffset =
      some (seedCall stage.displacement) := by
  cases stage
  · exact encode_decodes.2.2.2.2.2.2.2.2.2.1
  · exact encode_decodes.2.2.2.2.2.2.2.2.2.2.1
  · exact encode_decodes.2.2.2.2.2.2.2.2.2.2.2.1
  · exact encode_decodes.2.2.2.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem FieldStage.callPlacement (stage : FieldStage) {base : Val} (c : Invocation base) {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 stage.offset) (text : loaded encodeImage base s)
    (live : s.ms = none) (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 152#64)
    (target : canonical (base + BitVec.ofNat 64 stage.targetOffset) = true) :
    SeedCallPlacement encodeImage base c.auth (run stage.arguments s) stage.callOffset stage.displacement := by
  let args := stage.argumentEffect s live
  refine ⟨stage.callSite pc live,
    fragment_keepsText (stage.argumentPlacement pc text c.encodingCode live) c.encodingCode text,
    args.live, ⟨?_, ?_⟩, (stage.callTarget pc live).symm ▸ target⟩
  · rintro p ⟨j, fit, rfl⟩
    change j < 5 at fit
    rw [stage.callSite pc live, BitVec.add_assoc, ← BitVec.ofNat_add]
    have length : stage.callOffset + 5 ≤ byteLength encodeImage := by cases stage <;> decide +kernel
    exact c.encodingCode.code _ (by omega)
  · intro access found p hit
    simp only [seedCallAccess, List.mem_singleton] at found
    subst access
    obtain ⟨j, fit, rfl⟩ := hit
    change j < 8 at fit
    rw [args.stack, stack]
    have address : c.cpu.regs.get .rsp - 152#64 - 8#64 + BitVec.ofNat 64 j =
        (stackRegion c.cpu).base + BitVec.ofNat 64 (232 + j) := by
      change c.cpu.regs.get .rsp - 152#64 - 8#64 + BitVec.ofNat 64 j =
        c.cpu.regs.get .rsp - 392#64 + BitVec.ofNat 64 (232 + j)
      rw [BitVec.ofNat_add]
      bv_omega
    rw [address]
    have within := caller_region_contains_offset _ c.stackValid (232 + j) (by change 232 + j < 392; omega)
    exact ⟨c.addresses _ (.inr (.inl within)), c.stackWrite _ within⟩

theorem FieldStage.directPath (stage : FieldStage) {base : Val} (c : Invocation base) {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 stage.offset) (text : loaded encodeImage base s)
    (live : s.ms = none) (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 152#64)
    (target : canonical (base + BitVec.ofNat 64 stage.targetOffset) = true) :
    MachineSeedCallView seedDecode encodeImage base c.auth (run stage.arguments s)
      (stage.called s) stage.displacement :=
  machineSeedCall_replays seedDecode encodeImage base c.auth _ _ _ (by cases stage <;> decide)
    stage.callDecode (stage.callPlacement c pc text live stack target)

structure FieldCallState (stage : FieldStage) (base : Val) (s out : Cpu) : Prop where
  left : out.regs.get .rdi = stage.left s
  right : out.regs.get .rsi = stage.right s
  destinationX : stage = .multiplyX → out.regs.get .rdx = s.regs.get .rsp + 32#64
  destinationY : stage = .multiplyY → out.regs.get .rdx = s.regs.get .rsp + 64#64
  stack : out.regs.get .rsp = s.regs.get .rsp - 8#64
  point : out.regs.get .rbp = s.regs.get .rbp
  output : out.regs.get .rbx = s.regs.get .rbx
  pc : out.rip = base + BitVec.ofNat 64 stage.targetOffset
  returnWord : out.mem.readSize .q (out.regs.get .rsp) =
    base + BitVec.ofNat 64 (stage.callOffset + 5)
  live : out.ms = none

set_option maxRecDepth 12000 in
theorem FieldStage.calledEffect (stage : FieldStage) {base : Val} (c : Invocation base) {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 stage.offset) (text : loaded encodeImage base s)
    (live : s.ms = none) (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 152#64)
    (target : canonical (base + BitVec.ofNat 64 stage.targetOffset) = true) :
    FieldCallState stage base s (stage.called s) := by
  let args := stage.argumentEffect s live
  have direct := stage.directPath c pc text live stack target
  have effect : stage.called s =
      ((run stage.arguments s).push .q ((run stage.arguments s).rip + 5#64)).setRip
        ((run stage.arguments s).rip + 5#64 + stage.displacement) :=
    direct_call _ _ args.live ((stage.callTarget pc live).symm ▸ target)
  have reg (r : GPR) (other : r ≠ .rsp) :
      (stage.called s).regs.get r = (run stage.arguments s).regs.get r := by
    rw [effect]
    simp [Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem, Regs.get_set_ne, Ne.symm other]
  refine ⟨(reg _ (by decide)).trans args.left, (reg _ (by decide)).trans args.right,
    fun h => (reg _ (by decide)).trans (args.destinationX h),
    fun h => (reg _ (by decide)).trans (args.destinationY h), ?_,
    (reg _ (by decide)).trans args.point, (reg _ (by decide)).trans args.output,
    direct.pc.trans (stage.callTarget pc live), ?_, direct.live⟩
  · rw [direct.stack, args.stack]
  · rw [direct.returnWord, stage.callSite pc live, BitVec.add_assoc]
    cases stage <;> rfl

end Crypto.Ed25519.PointEncode.X86_64
