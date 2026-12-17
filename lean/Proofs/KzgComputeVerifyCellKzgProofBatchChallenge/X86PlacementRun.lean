import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86PlacementSafety
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.X86_64 (platformState byteView_write64)

open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Kzg.FrInverse.X86_64 (return_public return_grants)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.X86_64 (savedReg)

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}
variable {r d : Runtime base b q fixed adx auth} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}

open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open Iteration (Record record)
variable {image : Crypto.Kzg.CellChallenge.X86_64.Image} {f g : Record}

open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)

structure ToLoop (r : Runtime base b q fixed adx auth) (tick : Nat) (x : Point)
    (f : Record) (z : Point) : Prop where
  path : Prefix r tick x f z
  entered : Entered r z
  ready : b.Ready q
  bound : f.length ≤ 160

namespace ToLoop

theorem go (h : Screened r tick x f y none) :
    ∃ z, ToLoop r tick x (f ++ record (Block.request.trace y.cpu)) z := by
  obtain ⟨pos,ready,inputs⟩ := h.goal
  have act := h.frame.active
  have checked := Placement.checked act.context ready inputs pos (Counts.frame act)
  obtain ⟨placed,head⟩ := inputs.start ready (Counts.frame act)
  obtain ⟨z,path,live,same⟩ := act.execute (tick + f.length) checked placed.stack placed.live
  have loc : Located base .commitBound z.cpu := by
    have atHead := placed.pc
    unfold Located at pos
    rw [pos,BitVec.add_assoc] at atHead
    exact same.pc.trans atHead
  have inside := (ready.inside b.request (by simp)).2
  have stack : b.request.Disjoint (spill r.start) :=
    fun p hit => r.entry.regions.stackStorage p ⟨r.entry.spill_inside p hit.2,inside p hit.1⟩
  have dest : b.request.Disjoint b.output :=
    fun p hit => ready.separate p ⟨inside p hit.1,hit.2⟩

  have localsEq : locals y.cpu = locals (saved r.start) := by
    unfold locals saved
    rw [act.level,framed_stack];rfl
  have keep {reg : Region} (away : b.request.Disjoint reg) (sub : (locals y.cpu).Disjoint reg) :
      Same (byteView y.cpu.mem) (byteView (installed y.cpu).mem) reg := by
    rw [placed.memory]
    refine (ready.install_kept _ away).trans ?_
    have valid := (Counts.frame act).valid
    apply write_away _ _ _ (regionSlice_valid (locals y.cpu) 16 8 valid (by change 24 ≤ 24;decide))
    exact fun p hit => sub p ⟨regionSlice_inside _ 16 8 valid (by change 24 ≤ 24;decide) p hit.1,hit.2⟩
  have held : HeldFrame r.start b y.cpu (installed y.cpu) :=
    ⟨keep stack (by rw [localsEq];exact r.entry.local_spill),
     keep dest (fun p hit => r.entry.regions.stackOutput p ⟨act.inside p hit.1,hit.2⟩),
     same.platform.symm.trans path.platform⟩
  have sub : ∀ p, (locals (installed y.cpu)).Contains p → (Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.stack r.start).Contains p := by
    unfold locals;rw [placed.stack];exact act.inside

  have total := held.trans (same.held r.entry)
  refine ⟨z,h.path.next path,⟨⟨live,same.head head sub,loc⟩,
    h.frame.saved.trans total.spills,h.frame.output.trans total.output,
    total.platform.trans h.frame.fixedCPU⟩,ready,?_⟩
  rw [List.length_append,Iteration.record_length]
  exact Nat.add_le_add h.bound (Block.trace_bound _ _)

theorem pair {ta tb : Nat} (level : r.top = d.top)
    (a : Screened r ta x f z none) (c : Screened d tb y f t none) :
    ∃ g u v, ToLoop r ta x g u ∧ ToLoop d tb y g v := by
  obtain ⟨u,p⟩ := go a
  obtain ⟨v,w⟩ := go c
  obtain ⟨l,ready,inputs⟩ := a.goal
  obtain ⟨h,_,args⟩ := c.goal
  have eq := Placement.trace_same inputs args (l.trans h.symm)
    (a.frame.active.level.trans (level.trans c.frame.active.level.symm))
  rw [← eq] at w
  exact ⟨_,u,v,p,w⟩

#print axioms go
#print axioms pair
end ToLoop
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
