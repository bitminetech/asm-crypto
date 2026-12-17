import Proofs.BlsSkToPk.RISCVChildRun
import Proofs.KzgComputeBlobKzgProof.RISCVBridge
import Proofs.KzgComputeBlobKzgProof.RISCVCompression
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
open Crypto.RISCV64 (Reg reg_put reg_advance)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode run_append near_call_reg)

variable {base : Addr} {s u v : CPU} {size : Nat}
    {c : Invocation rom base s size}


structure Encoding (c : Invocation rom base s size) (u : CPU) : Prop where
  call : AtCall c u
  args : CompressArgs base s u size
  before : Intact c u
  loaded : CompressionLoaded c
  ram : CompressionRAM s size
  valid : Crypto.BlsG1Neg.Valid (Crypto.BlsG1Double.readPoint u.mem (buffers s size).point.base)

namespace Encoding
variable (e : Encoding c u)

def caller : Crypto.BlsG1Compress.RISCV64.Caller (compressBase base) :=
  compressionCaller e.call e.args e.loaded e.ram e.valid

include e in
theorem route : Delegated (scope rom base s size) (Crypto.BlsG1Compress.RISCV64.scope (compressBase base) u) := by
  have k := e.loaded u e.call.fixed e.args.pc
  have a := compress_regions e.args
  have rom_shared (p : Address) (z : ∃ r, rom r ∧ r.Contains p) : (scope rom base s size).shared p := by
    obtain ⟨r,hr,hp⟩ := z
    exact .inr (.inr (.inr ⟨r,(.inr (.inr (.inr (.inr (.inr hr))))),hp⟩))
  constructor
  · rintro p (code|data|inp)
    · exact .inl (rom_shared p (k.codeROM p code))
    · exact .inl (rom_shared p (k.dataROM p data))
    · rw [a.1] at inp
      exact .inr (.inr (.inl (e.call.ready.point_inside p inp)))
  · rintro p (out|st)
    · rw [a.2] at out
      exact .inr (.inr out)
    · exact .inl (compress_inside e.call p st)

include e in
theorem intact (keeps : ∀ p, (scope rom base s size).protected p →
    ¬(Crypto.BlsG1Compress.RISCV64.scope (compressBase base) u).exclusive p → v.mem.cells p = u.mem.cells p) : Intact c v := by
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


open Crypto.BlsSkToPk.RISCV64 (shifted restrictSchedule)

def context (env : Environment rom base s size) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (state : StateAgrees m u) : e.caller.Environment where
  schedule := restrictSchedule (shifted env.schedule tick) e.route.protects
  event i := env.event (tick + i)
  permitted i z := Crypto.Kzg.ComputeCells.RISCV64.restrict_event e.route (env.permitted (tick + i) z)
  machine := m
  board := board
  initial := state
  ram p hit := env.ram p (e.route.protects p hit)

end Encoding
#print axioms Encoding.route

end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
