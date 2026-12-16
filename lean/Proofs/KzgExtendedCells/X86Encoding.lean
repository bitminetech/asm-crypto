import Proofs.KzgExtendedCells.X86EncodeCall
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

open Crypto.X86_64 (Event)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.Kzg.Fft (cells Represents)
open EthLib.Cryptography.Bls (Fr)

structure Encoding {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) (env : Environment c)
    (u : Cpu) (i : Nat) (tick : Nat) : Prop where
  h : EncoderEntry profile base s u i
  image : EncoderImage base s

variable {profile : Profile} {base : Val} {s u out : Cpu} {c : Invocation profile base s} {env : Environment c}
    {i tick : Nat} (a : Encoding c env u i tick)

def Encoding.child : FrToBytes.X86_64.Invocation (encodeBase base) := a.h.call c a.image
def Encoding.Run (events : List Event) (out : Cpu) :=
  FrToBytes.X86_64.Nested.Run (parent := scope profile base s) a.child env tick events out

include a
theorem Encoding.pair {t v : Cpu} {d : Invocation profile base t} {e : Environment d}
    {n : Nat} (b : Encoding d e v i n)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (arr : poly s = poly t) (dst : output s = output t) :
    ∃ x y events, a.Run events x ∧ b.Run events y := by
  have same : FrToBytes.X86_64.SamePublic a.child b.child := by
    refine ⟨?_,?_,?_,?_⟩
    · change u.regs.get .rsp = v.regs.get .rsp
      rw [a.h.stack,b.h.stack,childStack,childStack,stack]
    · change u.regs.get .rdi = v.regs.get .rdi
      rw [a.h.source,b.h.source,arr]
    · change u.regs.get .rsi = v.regs.get .rsi
      rw [a.h.target,b.h.target,dst]
    · change u.mem.readSize .q (u.regs.get .rsp) = v.mem.readSize .q (v.regs.get .rsp)
      rw [a.h.link,b.h.link]
  obtain ⟨left,_,leftRun⟩ := FrToBytes.X86_64.Nested.run (parent := scope profile base s) a.child env tick
    (a.h.protect c) (a.h.use c)
  obtain ⟨right,_,rightRun⟩ := FrToBytes.X86_64.Nested.run (parent := scope profile base t) b.child e n
    (b.h.protect d) (b.h.use d)
  have eq := FrToBytes.X86_64.Nested.public_events same leftRun.fixed rightRun.fixed
  subst right
  exact ⟨_,_,_,leftRun,rightRun⟩

variable {events : List Event} (run : a.Run events out)
include run

theorem Encoding.Run.advance {x : Vector Fr 8192}
    (data : Represents (cells (poly s) (byteView u.mem)) x) (w : Written (output s) (byteView u.mem) x i) :
    Written (output s) (byteView out.mem) x (i+1) := by
  apply Written.advance c.outputValid rfl w a.h.fit data
  · rw [cells,cells,← a.h.input_eq,← a.h.output_eq]
    exact run.result.bytes
  · intro p hp off
    have held : (scope profile base s).protected p := .inr (.inr (.inr (.inr hp)))
    have noStack (f : (FrToBytes.X86_64.wideStack u).Contains p) : False :=
      c.stackOutput p ⟨a.h.stack_inside c p f,hp⟩
    have noOut (q : (FrToBytes.X86_64.outputRegion u).Contains p) : False := off (a.h.output_eq ▸ q)
    exact Crypto.Kzg.FrPow.X86_64.same_cell_of_read (run.kept p held (fun hit => hit.elim (fun f => noStack (owned_inside f)) noOut))

theorem Encoding.Run.preserve (p : Val) (hp : (scope profile base s).protected p)
    (stack : ¬(FrToBytes.X86_64.wideStack u).Contains p) (outputOff : ¬(output s).Contains p) :
    out.mem.read p = u.mem.read p := by
  have noOut (q : (FrToBytes.X86_64.outputRegion u).Contains p) : False := outputOff (a.h.output_inside c p q)
  exact run.kept p hp (fun hit => hit.elim (fun f => stack (owned_inside f)) noOut)

end Crypto.Kzg.ExtendedCells.X86_64
