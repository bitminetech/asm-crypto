import Proofs.KzgExtendedCells.X86Finish
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read abiPlatform)
open Crypto.Kzg.FrInverse.X86_64 (framed framed_stack framed_pc)
open Crypto.X86_64 (byteView_write64)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.Kzg.Fft (Represents cells)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.X86_64 (Event)
open Crypto.Baseline (Authority BorrowScope)
open Crypto.X86_64 (savedReg platformState)
open Crypto.X86_64.Linked (Family LinkedSchedule)
structure Call (profile : Profile) (base : Val) where
  cpu : Cpu
  ready : Invocation profile base cpu
  image : FftImage ready

  encoder : EncoderImage base cpu

structure PublicCall {profile : Profile} {base : Val} (a b : Call profile base) : Prop where
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  input : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
  destination : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi
  roots : a.cpu.regs.get .rdx = b.cpu.regs.get .rdx
  outputPtr : a.cpu.regs.get .rcx = b.cpu.regs.get .rcx
  link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

structure Result (profile : Profile) (base : Val) (s out : Cpu) : Prop where
  value : Answer (coeff s) (poly s) (table s) (output s) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView out.mem)
  status : out.regs.get .rax = 0
  link : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  platform : abiPlatform out = abiPlatform s
  unchanged : ∀ p, (scope profile base s).protected p → ¬(scope profile base s).exclusive p → out.mem.read p = s.mem.read p

private theorem scheduled_platform {Image : Type} {code : Family Image} {authority : Authority}
    {borrow : BorrowScope} {env : Crypto.X86_64.Environment borrow} {tick : Nat} {s out : Cpu} {events : List Event}
    (run : LinkedSchedule code authority env tick s events out) : platformState out = platformState s := by
  induction run with
  | nil => rfl
  | step live _ form _ _ _ ih => exact ih.trans (code.platform form _ live)

private theorem abi_of_platform {s t : Cpu} (h : platformState s = platformState t) :
    abiPlatform s = abiPlatform t :=
  congrArg (fun p => (p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)) h

private theorem observation_length (ops : List Instr) (s : Cpu) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [observations, Crypto.HMACSHA256.X86_64.rangeEvents, List.length_cons, ih]

def finishBound : Nat := finishCode.length

variable {profile : Profile} {base : Val} {s u out : Cpu} {i tick : Nat} {c : Invocation profile base s} {env : Environment c} {es : Trace}

theorem FinishRun.complete (p : Loop profile base s u 8192)
    (r : FinishRun (reversed := u) c env tick es out) : Result profile base s out ∧ es.length ≤ finishBound := by
  have h := p.payload.stable
  have same (q : Val) (hit : (scope profile base s).protected q) :=
    r.cells q hit
  have value : Answer (coeff s) (poly s) (table s) (output s) (byteView s.mem) (byteView out.mem) := by
    apply result (x := source s) c.canonicalInput.rep
    · apply same_array c.polyValid rfl p.payload.data
      exact fun q hit => same_cell_of_read (same q (.inr (.inr (.inr (.inl hit)))))
    · apply prefix_cells c.tableValid p.payload.roots
      exact fun q hit => same_cell_of_read (same q (.inr (.inr (.inl hit))))
    · apply Written.keep c.outputValid rfl p.payload.written
      exact fun q hit => same_cell_of_read (same q (.inr (.inr (.inr (.inr hit)))))
  have plat := abi_of_platform (scheduled_platform r.ran)
  refine ⟨⟨value,r.status,r.link,r.stack,r.live,r.saved,plat.trans h.platform,?_⟩,?_⟩
  · intro q hit off
    refine (same q hit).trans ?_
    rcases hit with shared | use
    · obtain ⟨r,l,g⟩ := shared
      exact h.fixed _ l _ g
    · exact False.elim (off use)
  · rw [r.nativeTrace,observation_length];exact le_rfl

end Crypto.Kzg.ExtendedCells.X86_64
