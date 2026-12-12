import Proofs.Ed25519Sign.X86Entry
import Proofs.Ed25519Expand.X86Images
import Proofs.Ed25519Hash.X86Decode

namespace Crypto.Ed25519.Sign.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)

abbrev LinkProfile := Crypto.Ed25519.Hash.X86_64.LinkProfile

def expandProfile : LinkProfile → Crypto.Ed25519.Expand.X86_64.LinkProfile
  | .unix => .unix
  | .windowsBaseline => .windowsBaseline
  | .windowsSha => .windowsSha

def childBase (base : Val) (stage : Stage) : Val :=
  base + BitVec.ofNat 64 (stageTarget stage)

def shaBase (profile : LinkProfile) (base : Val) : Val :=
  childBase base .nonceHash + Crypto.Ed25519.Hash.X86_64.shaBaseOffset profile

def rootText (base : Val) : Region := ⟨base, byteLength image⟩
def frame (s : Cpu) : Region := ⟨s.regs.get .rsp - 1712#64, 1712⟩
def returnWord (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def seedRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def signatureRegion (s : Cpu) : Region := ⟨s.regs.get .rdx, 64⟩
def modulusBase (base : Val) : Val := base + 7120#64
def basePoint (base : Val) : Val := base + 7256#64

theorem sha_from_expand (profile : LinkProfile) (base : Val) :
    childBase base .expand + Crypto.Ed25519.Expand.X86_64.hashOffset (expandProfile profile) =
      shaBase profile base := by
  cases profile <;> simp only [childBase, shaBase, expandProfile, stageTarget,
    Crypto.Ed25519.Expand.X86_64.hashOffset, Crypto.Ed25519.Hash.X86_64.shaBaseOffset,
    BitVec.add_assoc] <;> rfl

theorem hashes_share_sha (profile : LinkProfile) (base : Val) :
    childBase base .challengeHash + Crypto.Ed25519.Hash.X86_64.shaBaseOffset profile =
      shaBase profile base := rfl

theorem dispatch_child (stage : Stage) (base : Val) (cpu : Cpu)
    (pc : cpu.rip = base + BitVec.ofNat 64 (stageStart stage)) (live : cpu.ms = none) :
    arguments (Crypto.ChaCha20.X86_64.execute (stageSetup stage) cpu) =
      match stage with
      | .expand => (cpu.regs.get .rdi, cpu.regs.get .rsp, cpu.regs.get .rdx, cpu.regs.get .rcx)
      | .publicMultiply => (cpu.regs.get .rsp, basePoint base, cpu.regs.get .rsp + 352, cpu.regs.get .rcx)
      | .publicEncode => (cpu.regs.get .rsp + 352, cpu.regs.get .rsp + 96, cpu.regs.get .rdx, cpu.regs.get .rcx)
      | .nonceHash => (cpu.regs.get .rsp + 32, base + 1200, cpu.regs.get .rbx, cpu.regs.get .rsp + 128)
      | .nonceReduce => (cpu.regs.get .rsp + 128, cpu.regs.get .rsp + 256, cpu.regs.get .rdx, cpu.regs.get .rcx)
      | .nonceMultiply => (cpu.regs.get .rsp + 256, basePoint base, cpu.regs.get .rsp + 352, cpu.regs.get .rcx)
      | .nonceEncode => (cpu.regs.get .rsp + 352, cpu.regs.get .rsp + 64, cpu.regs.get .rdx, cpu.regs.get .rcx)
      | .challengeHash => (cpu.regs.get .rsp + 64, base + 1208, cpu.regs.get .rbx, cpu.regs.get .rsp + 192)
      | .challengeReduce => (cpu.regs.get .rsp + 192, cpu.regs.get .rsp + 288, cpu.regs.get .rdx, cpu.regs.get .rcx)
      | .challengeMultiply => (cpu.regs.get .rsp, cpu.regs.get .rsp + 288, cpu.regs.get .r12, cpu.regs.get .rsp + 320)
      | .unscale => (cpu.regs.get .rsp + 320, cpu.regs.get .r12 + 72, cpu.regs.get .r12, cpu.regs.get .rsp + 128)
      | .scalarAdd => (cpu.regs.get .rsp + 256, cpu.regs.get .rsp + 128, cpu.regs.get .r12, cpu.regs.get .rbp + 32) := by
  rw [(stage_arguments stage cpu live).1]
  cases stage <;> simp [stageArguments, pc, stageStart, basePoint, BitVec.add_assoc]

open Crypto.HMACSHA256.X86_64 (direct_call)
open private mov_effect lea_relative from Proofs.Ed25519Sign.X86Stages

theorem expand_child_effect (base : Val) (s : Cpu) (pc : s.rip = base + 17#64)
    (live : s.ms = none) (target : canonical (childBase base .expand) = true) :
    childEntry .expand s = {s with
      regs := ((((s.regs.set .rbx (s.regs.get .rsi)).set .rbp (s.regs.get .rdx)).set
        .r12 (modulusBase base)).set .rsi (s.regs.get .rsp)).set .rsp (s.regs.get .rsp - 8#64)
      rip := childBase base .expand
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 38#64)} := by
  let before := Crypto.ChaCha20.X86_64.execute (stageSetup .expand) s
  have ready : before = {s with
      regs := (((s.regs.set .rbx (s.regs.get .rsi)).set .rbp (s.regs.get .rdx)).set
        .r12 (modulusBase base)).set .rsi (s.regs.get .rsp)
      rip := base + 33#64} := by
    simp (config := {decide := true}) [before, stageSetup, Crypto.ChaCha20.X86_64.execute,
      mov_effect, lea_relative, live, pc, modulusBase, Regs.get_set_ne, BitVec.add_assoc]
  have destination : before.rip + 5#64 + callDelta .expand = childBase base .expand := by
    rw [ready, childBase, show callDelta .expand = 906#64 from by decide +kernel]
    simp [stageTarget, BitVec.add_assoc]
  have canon : canonical (before.rip + 5#64 + callDelta .expand) = true := destination.symm ▸ target
  have alive : before.ms = none := by rw [ready]; exact live
  change step (Crypto.SHA512Block.X86_64.seedCall (callDelta .expand)) before = _
  rw [show step (Crypto.SHA512Block.X86_64.seedCall (callDelta .expand)) before = _ from
    direct_call before _ alive canon, destination, ready]
  simp (config := {decide := true}) [Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem,
    Regs.get_set_ne, BitVec.add_assoc]

set_option maxHeartbeats 4000000 in
theorem child_dispatch_model (stage : Stage) (base : Val) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart stage)) (live : s.ms = none)
    (target : X86.canonical (childBase base stage) = true) :
    let setup := Crypto.ChaCha20.X86_64.execute (stageSetup stage) s
    childEntry stage s =
      {setup with
        rip := childBase base stage
        regs := setup.regs.set .rsp (s.regs.get .rsp - 8#64)
        mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (stageSite stage + 5))} := by
  let setup := Crypto.ChaCha20.X86_64.execute (stageSetup stage) s
  have args := stage_arguments stage s live
  have site : setup.rip = base + BitVec.ofNat 64 (stageSite stage) := by
    rw [show setup.rip = _ from args.2.2.2, pc, stageSite, BitVec.ofNat_add, BitVec.add_assoc]
  have destination : setup.rip + 5#64 + callDelta stage = childBase base stage := by
    rw [site, childBase, callDelta, BitVec.ofNat_add]
    bv_omega
  have executing : setup.ms = none := setup_live stage s live
  have good : X86.canonical (setup.rip + 5#64 + callDelta stage) = true := destination.symm ▸ target
  have jump := direct_call setup (callDelta stage) executing good
  change step (Crypto.SHA512Block.X86_64.seedCall (callDelta stage)) setup = _
  rw [show step (Crypto.SHA512Block.X86_64.seedCall (callDelta stage)) setup = _ from jump, destination]
  change (setup.push Size.q (setup.rip + 5#64)).setRip (childBase base stage) = {setup with
    rip := childBase base stage
    regs := setup.regs.set .rsp (s.regs.get .rsp - 8#64)
    mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (stageSite stage + 5))}
  have stack : setup.regs.get .rsp = s.regs.get .rsp := args.2.1
  have memory : setup.mem = s.mem := args.2.2.1
  simp (config := {decide := true}) [Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem, stack, memory,
    site, BitVec.ofNat_add, BitVec.add_assoc]

theorem child_dispatch_frame (stage : Stage) (base : Val) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart stage)) (live : s.ms = none)
    (target : canonical (childBase base stage) = true) (p : Val)
    (outside : 8 ≤ (p - (s.regs.get .rsp - 8#64)).toNat) :
    (childEntry stage s).mem.read p = s.mem.read p := by
  rw [child_dispatch_model stage base s pc live target]
  exact Crypto.HMACSHA256.X86_64.store64_outside _ _ _ _ outside

#print axioms child_dispatch_model
#print axioms expand_child_effect
#print axioms sha_from_expand
#print axioms dispatch_child

end Crypto.Ed25519.Sign.X86_64
