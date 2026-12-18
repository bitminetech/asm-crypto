import Proofs.BlsAggregate.X86Start

set_option maxRecDepth 24000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule Family)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (byteView DataByte)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

variable [FeatureProfile]

structure SamePublic (s t : Cpu) : Prop extends Public s t where
  input : listBase s = listBase t
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)
  signatures : entries s = entries t

def instructionBound (s : Cpu) := (entries s).length * roundBound + publishBound + 104

variable {s t : Cpu} {a d : Authority}

theorem to_exit (A : Resources s a) (B : Resources t d) (same : SamePublic s t) :
    ∃ e x y, Path hasADX s.rip a s e x ∧ Path hasADX t.rip d t e y ∧
      e.length ≤ (entries s).length * roundBound + publishBound + 96 ∧ Exit s x ∧ Exit t y := by
  obtain ⟨l,pa⟩ := A.capture
  obtain ⟨r,pb⟩ := B.capture
  have common := capture_public s t A.live B.live same.pc same.stack same.input
  rw [← common] at pb
  have size : (parentTrace capture s).length = 13 := by rw [events_length];decide +kernel
  have count : (entries s).length = (header s).count := Header.count_eq _ _
  cases ks : entries s with
  | nil =>
    have kt := same.signatures.symm.trans ks
    obtain ⟨x,ex⟩ := A.nil l ks
    obtain ⟨y,ey⟩ := B.nil r kt
    have obs : parentTrace emptyList (afterCapture s) = parentTrace emptyList (afterCapture t) := by
      rw [empty_events _ l.live,empty_events _ r.live,l.empty_pc ks,r.empty_pc kt,same.pc]
    rw [← obs] at y
    refine ⟨_,_,_,pa.append x,pb.append y,?_,ex,ey⟩
    rw [List.length_append,size,events_length]
    have two : emptyList.length = 2 := by decide +kernel
    rw [two]
    exact Nat.le_trans (by decide : 13 + 2 ≤ 96) (Nat.le_add_left _ _)
  | cons k tail =>
    have kt := same.signatures.symm.trans ks
    have nz : (header s).count ≠ 0 := by rw [← count,ks,List.length_cons];omega
    have nonzero : (header t).count ≠ 0 := by rw [← same.layout];exact nz
    obtain ⟨px,hx⟩ := A.start l nz
    obtain ⟨py,hy⟩ := B.start r nonzero
    have cx := l.pc
    have cy := r.pc
    rw [if_neg nz] at cx
    rw [if_neg nonzero,← same.pc] at cy
    have obs := setup_public (base := s.rip) l.live r.live cx cy (by rw [l.stack,r.stack,same.stack])
    rw [← obs] at py
    rw [ks] at hx
    rw [kt] at hy
    obtain ⟨e,u,v,lu,rv,n,hu,hv⟩ := aggregate same.toPublic A.toLoopResources B.toLoopResources hx hy
    obtain ⟨f,x,y,ex,ey,g,fx,fy⟩ := publish_pair same.toPublic A.toPublishResources B.toPublishResources ks kt hu hv
    refine ⟨_,_,_,((pa.append px).append lu).append ex,((pb.append py).append rv).append ey,?_,fx,fy⟩
    rw [List.length_append,List.length_append,List.length_append,size,events_length]
    have m : setup.length = 83 := by decide +kernel
    rw [m]
    omega

theorem paired_serial (A : Resources s a) (B : Resources t d) (same : SamePublic s t) :
    ∃ u v e, Path hasADX s.rip a s e u ∧ Path hasADX t.rip d t e v ∧
      e.length ≤ instructionBound s ∧ Result s u ∧ Result t v := by
  obtain ⟨e,x,y,l,r,n,f,g⟩ := to_exit A B same
  obtain ⟨sa,ra⟩ := finish A.final l f
  obtain ⟨sb,rb⟩ := finish B.final r g
  have ret := restore_public x y f.live g.live (by rw [f.pc,g.pc,same.pc])
    (by rw [f.stack,g.stack,layoutAt,layoutAt,same.stack])
  rw [← ret] at sb
  refine ⟨_,_,_,sa,sb,?_,ra,rb⟩
  rw [List.length_append,events_length]
  have m : restore.length = 8 := by decide +kernel
  rw [m]
  unfold instructionBound
  omega

#print axioms to_exit
#print axioms paired_serial

end Crypto.BlsAggregate.X86_64
