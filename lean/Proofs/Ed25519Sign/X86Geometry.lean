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
  cases stage <;> simp [stageArguments, pc, stageStart, basePoint, BitVec.add_assoc] <;> rfl

#print axioms sha_from_expand
#print axioms dispatch_child

end Crypto.Ed25519.Sign.X86_64
