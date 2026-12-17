import Proofs.KzgComputeBlobKzgProof.X86Bridge
import Proofs.KzgComputeBlobKzgProof.X86ADXCompression
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64.ADX

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open X86
open Crypto.ChaCha20.X86_64 (execute)

variable {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat}
    {c : Invocation rom profile base s size}

local instance activeProfile : Crypto.BlsG1Affine.X86_64.FeatureProfile := ⟨true⟩

structure Encoding (c : Invocation rom profile base s size) (u : Cpu) : Prop where
  call : AtCall c u
  args : CompressArgs base s u size
  before : Intact c u
  loaded : CompressionLoaded c
  valid : Crypto.BlsG1Neg.Valid (Crypto.BlsG1Double.readPoint (Crypto.X86_64.byteView u.mem) (buffers s size).point.base)

namespace Encoding
variable (e : Encoding c u)

def caller : Crypto.BlsG1Compress.X86_64.ADX.Caller (compressBase base) :=
  compressionCaller e.call e.args e.loaded e.valid

include e in
theorem route : Delegated (scope rom profile base s size) (Crypto.BlsG1Compress.X86_64.ADX.scope (compressBase base) u) := by
  have k := e.loaded u e.call.fixed e.args.pc
  have a := compress_regions e.args
  have rom_shared (p : Address) (z : ∃ r, rom r ∧ r.Contains p) : (scope rom profile base s size).shared p := by
    obtain ⟨r,hr,hp⟩ := z
    exact .inr (.inr (.inr ⟨r,(.inr (.inr (.inl hr))),hp⟩))
  constructor
  · rintro p (code|data|ret|inp)
    · exact .inl (rom_shared p (k.codeROM p code))
    · exact .inl (rom_shared p (k.dataROM p data))
    · exact .inr (.inl (e.call.parent.link_inside e.call.stack p ret))
    · rw [a.1] at inp
      exact .inr (.inr (.inl (e.call.ready.point_inside p inp)))
  · rintro p (out|st)
    · rw [a.2] at out
      exact .inr (.inr out)
    · exact .inl (compress_inside e.call p st)

include e in
theorem intact (keeps : ∀ p, (scope rom profile base s size).protected p →
    ¬(Crypto.BlsG1Compress.X86_64.ADX.scope (compressBase base) u).exclusive p → v.mem.read p = u.mem.read p) : Intact c v := by
  constructor
  · intro p hit
    exact (keeps p (.inl hit) (fun own =>
      c.mapping.apart p hit (e.route.exclusive p own))).trans (e.before.shared p hit)
  · intro p hit
    have localHit := saves_inside c p hit
    have st := c.local_inside p localHit
    refine (keeps p (.inr (.inl st)) ?_).trans (e.before.saved p hit)
    rintro (out|stack)
    · rw [(compress_regions e.args).2] at out
      exact c.mapping.stackOutput p ⟨st,out⟩
    · exact compress_separate e.call p ⟨stack,localHit⟩


def context (env : Environment c) (tick : Nat) : e.caller.Environment :=
  Crypto.Kzg.ComputeCells.X86_64.nested env tick e.route

end Encoding
#print axioms Encoding.route

end Crypto.Kzg.ComputeBlobKzgProof.X86_64.ADX
