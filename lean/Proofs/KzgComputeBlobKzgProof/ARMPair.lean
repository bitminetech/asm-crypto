import Proofs.KzgComputeBlobKzgProof.ARMSemantic
import Proofs.KzgComputeBlobKzgProof.ARMMark
import Proofs.KzgComputeCells.ARMDecodePair
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open EthLib.Cryptography.Kzg (Blob)
def source (s : State) : Blob :=
  Crypto.Kzg.BlobToPoly.ARM64.inputVector (n := 4096) s.mem (s.readReg64 .x1)

open Crypto.Kzg.ComputeCells.ARM64 (restrict_event nested_holds linked_keeps linked_permissions)

def commitmentBytes (s : State) : Vector UInt8 48 :=
  Crypto.ChaCha20.readBytes s.mem (buffers s 0).z 48

structure Public (s t : State) (size : Nat) : Prop where
  stack : s.sp = t.sp
  link : s.readReg64 .lr = t.readReg64 .lr
  areas : buffers s size = buffers t size
  blob : source s = source t
  point : commitmentBytes s = commitmentBytes t

variable {base : Word} {s t u v : State} {size tick : Nat}
    {c : Invocation rom base s size} {d : Invocation rom base t size}

theorem Public.stack_eq (h : Public s t size) : localStack s = localStack t :=
  congrArg (· - 96#64) h.stack

theorem adapt_parse {h : AtCall c u} {args : ParseArgs base s u size}
    {env : Environment rom base s size}
    {events : Trace} {out : State} (run : Crypto.Kzg.BlobToPoly.ARM64.SerialResult (parser h args).borrowed out events) :
    ∃ out, ParseRun h args env tick events out := by
  obtain ⟨out,path,bound,result,access⟩ := Crypto.Kzg.BlobToPoly.ARM64.decode_schedule (parser h args) (parseEnv h args env tick) run
  have route := (args.delegate (rom := rom) h.parent)
  refine ⟨out,path,result,bound,?_,?_,?_⟩
  · exact fun e hit => route.widen (access e hit)
  · intro p hit away
    apply linked_keeps path (nested_holds env tick route hit)
    exact fun e he w => away ((access e he).2.1 p w)
  · exact fun _ hit => linked_permissions path (nested_holds env tick route hit)


theorem parse_pair {h : AtCall c u} {args : ParseArgs base s u size}
    {env : Environment rom base s size}
    {g : AtCall d v} {other : ParseArgs base t v size}
    {alt : Environment rom base t size}
    (same : Crypto.Kzg.BlobToPoly.ARM64.SamePublic (parser h args).borrowed (parser g other).borrowed) :
    ∃ events left right,
      ParseRun h args env tick events left ∧
      ParseRun g other alt tick events right := by
  obtain ⟨_,_,es,a,b⟩ := Crypto.Kzg.BlobToPoly.ARM64.serial_pair same
  obtain ⟨_,patha⟩ := adapt_parse (h := h) (args := args) (env := env) (tick := tick) a
  obtain ⟨_,pathb⟩ := adapt_parse (h := g) (args := other) (env := alt) (tick := tick) b
  exact ⟨es,_,_,patha,pathb⟩

#print axioms parse_pair


end Crypto.Kzg.ComputeBlobKzgProof.ARM64
