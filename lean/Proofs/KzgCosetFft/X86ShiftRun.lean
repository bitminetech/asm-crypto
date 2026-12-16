import Proofs.KzgCosetFft.X86ShiftCall
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.CosetFft.X86_64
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
open Crypto.Kzg.ShiftVals (valuesArea valueArea)
open Crypto.Kzg.FrInverse (decodeValue encodeValue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

structure Shifting {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) (env : Environment c)
    (u : Cpu) (tick : Nat) : Prop where
  h : ShiftEntry profile base s u
  image : ShiftImage c

variable {profile : Profile} {base : Val} {s u out : Cpu} {c : Invocation profile base s} {env : Environment c}
    {tick : Nat} (a : Shifting c env u tick)

def Shifting.child : ShiftVals.X86_64.Entry (shiftBase base) := a.h.call c a.image

def Shifting.Run (events : List Event) (out : Cpu) :=
  ShiftVals.X86_64.Nested.Run (parent := scope profile base s) a.child env tick events out

include a
theorem Shifting.pair {t v : Cpu} {d : Invocation profile base t} {e : Environment d}
    {n : Nat} (b : Shifting d e v n)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (req : args s = args t) :
    ∃ x y events, a.Run events x ∧ b.Run events y ∧
      events.length ≤ ShiftVals.X86_64.stepBound (args s).n := by
  have dir : backward s = backward t := congrArg Request.inverse req
  have same : ShiftVals.X86_64.SamePublic a.child.borrowed b.child.borrowed := by
    refine ⟨congrArg Request.n req,?_,?_,?_,?_,?_⟩
    · change u.regs.get .rsp = v.regs.get .rsp
      rw [a.h.stack,b.h.stack,childStack,childStack,sp]
    · change u.regs.get .rdi = v.regs.get .rdi
      rw [a.h.vals,b.h.vals,req]
    · change u.regs.get .rsi = v.regs.get .rsi
      rw [a.h.count,b.h.count,req]
    · change u.regs.get .rdx = v.regs.get .rdx
      rw [a.h.source,b.h.source,dir]
    · change u.mem.readSize .q (u.regs.get .rsp) = v.mem.readSize .q (v.regs.get .rsp)
      rw [a.h.link,b.h.link,dir]
  obtain ⟨_,_,events,bound,left,right,f,r,g,q⟩ := ShiftVals.X86_64.paired same
  obtain ⟨_,leftRun⟩ := ShiftVals.X86_64.Nested.run (parent := scope profile base s) a.child env tick
    (a.h.protect c) (a.h.use c) left f r
  obtain ⟨_,rightRun⟩ := ShiftVals.X86_64.Nested.run (parent := scope profile base t) b.child e n
    (b.h.protect d) (b.h.use d) right g q
  exact ⟨_,_,events,leftRun,rightRun,bound⟩

variable {events : List Event} (run : a.Run events out)
include run

theorem Shifting.Run.shifted : Shifted (args s) (byteView u.mem) (byteView out.mem) := by
  intro i hi
  have y := run.values i hi
  change (readLimbs (byteView out.mem) (valueArea (u.regs.get .rdi) (args s).n i).base).value =
    encodeValue (decodeValue (readLimbs (byteView u.mem) (valueArea (u.regs.get .rdi) (args s).n i).base).value *
      Fr.powNat (decodeValue (readLimbs (byteView u.mem) (ShiftVals.X86_64.factorArea u).base).value) i) at y
  rw [a.h.factor_value c,a.h.vals] at y
  exact y

theorem Shifting.Run.keep (p : Val) (held : (scope profile base s).protected p)
    (stack : ¬(ShiftVals.X86_64.stackArea u).Contains p) (data : ¬(poly s).Contains p) :
    out.mem.read p = u.mem.read p :=
  run.kept p held (fun hit => hit.elim stack (fun y => data (a.h.state ▸ y)))

theorem Shifting.Run.saved (p : Val) (hit : (outerSaves s).Contains p) :
    out.mem.read p = u.mem.read p :=
  run.keep a p (.inr (.inl (c.outer_saves_inside p hit))) (a.h.stack_away c p hit)
    (fun q => c.stackPoly p ⟨c.outer_saves_inside p hit,q⟩)

theorem Shifting.Run.fixed {r : Region} (l : r ∈ fixedRegions profile base s) (p : Val) (hit : r.Contains p) :
    out.mem.read p = s.mem.read p :=
  (run.keep a p (.inl ⟨_,l,hit⟩) (fun f => c.frameFixed r l p ⟨a.h.stack_inside c p f,hit⟩)
    (fun q => c.polyFixed r l p ⟨q,hit⟩)).trans (a.h.fixed r l p hit)

end Crypto.Kzg.CosetFft.X86_64
