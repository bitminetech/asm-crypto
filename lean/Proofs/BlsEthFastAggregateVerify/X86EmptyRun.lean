import Proofs.BlsEthFastAggregateVerify.X86EmptyLog
import Proofs.BlsEthFastAggregateVerify.X86EmptyEffect

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsEthFastAggregateVerify.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsEthFastAggregateVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}


open Empty
open Crypto.BlsXmd.X86_64 (record record_data)
open Crypto.BlsG1Neg.X86_64 (observations)
open Crypto.ARM64.Imported (caller_region_contains_offset)

attribute [local irreducible] start checked screen

theorem Entry.slice (p : Entry l msg dst base fast auth a) (i n : Nat) (fit : i+n ≤ 96)
    (q : Val) (hit : DataByte ⟨false,l.signature+BitVec.ofNat 64 i,n⟩ q) :
    canonical q = true ∧ auth.readable q := by
  obtain ⟨j,h,rfl⟩ := hit
  change j < n at h
  apply p.sigRead
  change l.sig.Contains (l.signature + BitVec.ofNat 64 i + BitVec.ofNat 64 j)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact caller_region_contains_offset _ p.inputs.valid.signature (i+j) (by change i+j < 96; omega)

theorem Entry.tail_access (p : Entry l msg dst base fast auth a) (pc : Val) :
    Allowed auth (record pc tailScan (tailRows l.signature)) := by
  intro e member d hit
  have h := record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩)
  simp only [tailRows,List.flatten_cons,List.flatten_nil,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p.slice 1 1 (by decide)
  · exact p.slice 2 2 (by decide)
  · exact p.slice 4 4 (by decide)
  · exact p.slice 8 8 (by decide)
  · exact p.slice 16 8 (by decide)
  · exact p.slice 24 8 (by decide)
  · exact p.slice 32 8 (by decide)
  · exact p.slice 40 8 (by decide)
  · exact p.slice 48 8 (by decide)
  · exact p.slice 56 8 (by decide)
  · exact p.slice 64 8 (by decide)
  · exact p.slice 72 8 (by decide)
  · exact p.slice 80 8 (by decide)
  · exact p.slice 88 8 (by decide)

def skipLog (base : Val) (l : Layout) :=
  record (base+74#64) tailScan (tailRows l.signature) ++ record (base+135#64) testTail [[]]

def emptyLog (base : Val) (l : Layout) (tag : BitVec 8) :=
  (record (base+69#64) Empty.header [[⟨false,l.signature,1⟩],[]] ++
    (if tag = 192#8 then skipLog base l else [])) ++
    record (base+138#64) Empty.publish [[],[],[⟨true,l.output,8⟩]]

theorem Entry.empty_pc (p : Entry l msg dst base fast auth a) (fit : l.fits) (z : l.keys.count = 0) :
    (screen a).rip = base + 69#64 := by rw [p.screen_pc fit,if_pos z]

theorem Entry.target (p : Entry l msg dst base fast auth a) (fit : l.fits) (z : l.keys.count = 0) :
    canonical ((screen a).rip + 69#64) = true := by
  rw [p.empty_pc fit z,BitVec.add_assoc]
  exact (p.code.code 138 (by cases fast <;> decide +kernel)).1

theorem Entry.selected_path (p : Entry l msg dst base fast auth a) (fit : l.fits) (z : l.keys.count = 0) :
    LinkedReplay (family fast base) auth (branch (screen a))
      (if first (screen a) = 192#8 then skipLog base l else []) (selected (screen a)) := by
  have h := pre _ p.screen_regs.live (p.target fit z)
  rw [selected]
  split
  · rename_i ok
    have pc : (branch (screen a)).rip = base+74#64 := by
      rw [h.pc,if_pos ok,p.empty_pc fit z,BitVec.add_assoc]
      rfl
    have image : loaded (bytes fast) base (branch (screen a)) := by
      intro j hit
      change UInt8.ofBitVec ((branch (screen a)).mem.read _) = _
      rw [h.memory]
      exact p.image _ (p.frame_screen.effect l) j hit
    have r := scan_tail _ h.live
    have reads : Allowed auth (observations tailScan (branch (screen a))) := by
      rw [tail_log _ h.live,h.registers,p.screen_regs.signature]
      exact p.tail_access _
    have x := linked (blocks fast).2.1 pc image p.code reads r.live
    rw [tail_log _ h.live,pc,h.registers,p.screen_regs.signature] at x
    obtain ⟨_,_,_,live,_⟩ := test_effect _ r.live
    have loc : (execute tailScan (branch (screen a))).rip = base+135#64 := by
      rw [r.pc,pc,BitVec.add_assoc]
      rfl
    have loaded' : loaded (bytes fast) base (execute tailScan (branch (screen a))) := by
      intro j hit
      change UInt8.ofBitVec ((execute tailScan (branch (screen a))).mem.read _) = _
      rw [r.memory]
      exact image j hit
    have y := linked (blocks fast).2.2.1 loc loaded' p.code (by
      rw [test_log]
      intro e member d hit
      have := record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩)
      simp at this) live
    rw [test_log,loc] at y
    exact x.append y
  · exact .nil _

def finished (a : Cpu) := execute Empty.publish (selected (screen a))

theorem Entry.empty_run (p : Entry l msg dst base fast auth a) (fit : l.fits) (z : l.keys.count = 0) :
    LinkedReplay (family fast base) auth (screen a) (emptyLog base l (first (screen a))) (finished a) := by
  have pc := p.empty_pc fit z
  have can := p.target fit z
  have live := p.screen_regs.live
  have image := p.image _ (p.frame_screen.effect l)
  have h := pre _ live can
  have rd : Allowed auth (observations Empty.header (screen a)) := by
    rw [header_log _ live,p.screen_regs.signature]
    intro e member d hit
    have h := record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩)
    simp at h
    subst d
    simpa using p.slice 0 1 (by decide)
  have x := linked (blocks fast).1 pc image p.code rd h.live
  rw [header_log _ live,pc,p.screen_regs.signature] at x
  have r := Empty.result _ live can
  have endpc : (selected (screen a)).rip = base+138#64 := by rw [r.pc,pc,BitVec.add_assoc]; rfl
  have loaded' : loaded (bytes fast) base (selected (screen a)) := by
    intro j hit
    change UInt8.ofBitVec ((selected (screen a)).mem.read _) = _
    rw [r.memory]
    exact image j hit
  have wr : Allowed auth (observations Empty.publish (selected (screen a))) := by
    rw [publish_log _ r.live,r.output,p.screen_regs.output]
    intro e member d hit
    have hg := record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩)
    simp at hg
    subst d
    exact p.publish
  have y := linked (blocks fast).2.2.2 endpc loaded' p.code wr (publish_effect _ r.live).2.1
  rw [publish_log _ r.live,endpc,r.output,p.screen_regs.output] at y
  exact (x.append (p.selected_path fit z)).append y

#print axioms Entry.slice
#print axioms Entry.tail_access
#print axioms Entry.empty_pc
#print axioms Entry.target
#print axioms Entry.selected_path
#print axioms Entry.empty_run

end Crypto.BlsEthFastAggregateVerify.X86_64.Stages
