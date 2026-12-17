import Proofs.KzgComputeBlobKzgProof.RISCVSemantic
import Proofs.KzgComputeBlobKzgProof.RISCVMark
import Proofs.KzgComputeCells.RISCVDecodePair
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort

open EthLib.Cryptography.Kzg (Blob)
def source (s : CPU) : Blob :=
  Crypto.Kzg.BlobToPoly.RISCV64.inputVector (n := 4096) s.mem (s.reg 11#5)

open Crypto.Kzg.ComputeCells.RISCV64 (restrict_event nested_holds sail_keeps sail_permissions)

def commitmentBytes (s : CPU) : Vector UInt8 48 :=
  Crypto.ChaCha20.readBytes s.mem (buffers s 0).z 48

structure Public (s t : CPU) (size : Nat) : Prop where
  stack : s.reg 2#5 = t.reg 2#5
  link : s.reg 1#5 = t.reg 1#5
  areas : buffers s size = buffers t size
  blob : source s = source t
  point : commitmentBytes s = commitmentBytes t

variable {base : Addr} {s t u v : CPU} {size tick : Nat}
    {c : Invocation rom base s size} {d : Invocation rom base t size}

theorem Public.stack_eq (h : Public s t size) : localStack s = localStack t :=
  congrArg (· - 112#64) h.stack

theorem adapt_parse {h : AtCall c u} {args : ParseArgs base s u size}
    {env : Environment rom base s size} {m : Machine} {board : ScalarBoard m} {initial : StateAgrees m u}
    {events : Trace} {out : CPU} (run : Crypto.Kzg.BlobToPoly.RISCV64.SerialResult (parser h args).borrowed out events) :
    ∃ out last, ParseRun h args env tick board initial events last out := by
  obtain ⟨out,path,bound,result,access⟩ := Crypto.Kzg.BlobToPoly.RISCV64.decode_schedule (parser h args) (parseEnv h args env tick board initial) run
  have route := (args.delegate (rom := rom) h.parent)
  refine ⟨out.1,out.2,path,result,bound,?_,?_,?_⟩
  · exact fun e hit a seen => route.widen (access e hit a seen)
  · intro p hit away
    apply sail_keeps path.1 (fun op => ⟨.core (.core (.core op)),rfl,rfl⟩)
      (nested_holds env.schedule tick route hit)
    exact fun e he a ha w => away ((access e he a ha).2.1 p w)
  · intro p hit
    exact sail_permissions path.1 (fun op => ⟨.core (.core (.core op)),rfl,rfl⟩)
      (nested_holds env.schedule tick route hit)


theorem parse_pair {h : AtCall c u} {args : ParseArgs base s u size}
    {env : Environment rom base s size} {m : Machine} {board : ScalarBoard m} {initial : StateAgrees m u}
    {g : AtCall d v} {other : ParseArgs base t v size}
    {alt : Environment rom base t size} {o : Machine} {bd : ScalarBoard o} {init : StateAgrees o v}
    (same : Crypto.Kzg.BlobToPoly.RISCV64.SamePublic (parser h args).borrowed (parser g other).borrowed) :
    ∃ events left right west east,
      ParseRun h args env tick board initial events west left ∧
      ParseRun g other alt tick bd init events east right := by
  obtain ⟨_,_,es,a,b⟩ := Crypto.Kzg.BlobToPoly.RISCV64.serial_pair same
  obtain ⟨_,_,patha⟩ := adapt_parse (h := h) (args := args) (env := env) (tick := tick) (board := board) (initial := initial) a
  obtain ⟨_,_,pathb⟩ := adapt_parse (h := g) (args := other) (env := alt) (tick := tick) (board := bd) (initial := init) b
  exact ⟨es,_,_,_,_,patha,pathb⟩

#print axioms parse_pair


end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
