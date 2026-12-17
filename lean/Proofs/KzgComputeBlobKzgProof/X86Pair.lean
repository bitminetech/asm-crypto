import Proofs.KzgComputeBlobKzgProof.X86Semantic
import Proofs.KzgComputeBlobKzgProof.X86Mark
import Proofs.KzgComputeCells.X86DecodePair
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open EthLib.Cryptography.Kzg (Blob)
def source (s : Cpu) : Blob :=
  Crypto.Kzg.BlobToPoly.X86_64.inputVector (n := 4096) s.mem (s.regs.get .rsi)

open Crypto.Kzg.ComputeCells.X86_64 (restrict_event nested_holds linked_keeps)

def commitmentBytes (s : Cpu) : Vector UInt8 48 :=
  Crypto.ChaCha20.readBytes (Crypto.X86_64.byteView s.mem) (buffers s 0).z 48

structure Public (s t : Cpu) (size : Nat) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)
  areas : buffers s size = buffers t size
  blob : source s = source t
  point : commitmentBytes s = commitmentBytes t

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size tick : Nat}
    {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}

theorem Public.stack_eq (h : Public s t size) : localStack s = localStack t :=
  congrArg (· - 64#64) h.stack

theorem adapt_parse {h : AtCall c u} {args : ParseArgs base s u size}
    {env : Environment c}
    {events : Trace} {out : Cpu} (run : Crypto.Kzg.BlobToPoly.X86_64.SerialResult (physicalParser h args).borrowed out events) :
    ∃ out, ParseRun h args env tick events out := by
  obtain ⟨out,path,bound,result,access⟩ := Crypto.Kzg.BlobToPoly.X86_64.decode_schedule (physicalParser h args) (parseEnv h args env tick) run
  have route := (args.delegate (rom := rom) (profile := profile) h.parent)
  refine ⟨out,path,result,bound,?_,?_⟩
  · exact fun e hit => route.widen (access e hit)
  · intro p hit away
    apply linked_keeps path (nested_holds env tick route hit)
    exact fun e he w => away ((access e he).2.1 p w)


theorem parse_pair {h : AtCall c u} {args : ParseArgs base s u size}
    {env : Environment c}
    {g : AtCall d v} {other : ParseArgs base t v size}
    {alt : Environment d}
    (same : Crypto.Kzg.BlobToPoly.X86_64.SamePublic (physicalParser h args).borrowed (physicalParser g other).borrowed) :
    ∃ events left right,
      ParseRun h args env tick events left ∧
      ParseRun g other alt tick events right := by
  obtain ⟨_,_,es,a,b⟩ := Crypto.Kzg.BlobToPoly.X86_64.serial_pair same
  obtain ⟨_,patha⟩ := adapt_parse (h := h) (args := args) (env := env) (tick := tick) a
  obtain ⟨_,pathb⟩ := adapt_parse (h := g) (args := other) (env := alt) (tick := tick) b
  exact ⟨es,_,_,patha,pathb⟩

#print axioms parse_pair


end Crypto.Kzg.ComputeBlobKzgProof.X86_64
