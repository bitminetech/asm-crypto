import Proofs.BlsXmd.ARMPlan

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 790000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_sp view_live view_pc view_mem view_scoped code_view)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (Replay localInstruction checkStraightLine_permitted)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion)
open Crypto.Kzg.Challenge.ARM64 (linked_readable)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

abbrev Context.Call (c : Context) := Called c.sc c.image.fast c.image c.base

variable {c : Context} {p : Plan c} {s out : CPU} {site : HashSite}
  {a : ByteArray} {events : List InstructionObservation} {i : Nat}

theorem entry_saved (site : HashSite) (image : Image) (base : Address) (s : CPU)
    (i : Fin 12) :
    let r := Reg.gpr (BitVec.ofNat 5 (18 + i.val))
    (site.entry image base s).readReg64 r = s.readReg64 r := by
  have small : 18 + i.val < 32 := by omega
  have apart (j : Nat) (le : j < 18 ∨ j = 30) :
      BitVec.ofNat 5 (18 + i.val) ≠ BitVec.ofNat 5 j := by
    intro h
    have eq := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat] at eq
    omega
  simp (config := {decide := true}) [HashSite.entry,packetState,Arm64.State.setMem,
    Arm64.State.setPC,Arm64.State.writeReg64,Arm64.State.readReg64,RegFile.read,RegFile.write,
    apart 0 (by decide),apart 1 (by decide),
    apart 10 (by decide),apart 11 (by decide),apart 13 (by decide),apart 30 (by decide)]

theorem kept_reg (run : c.Call s out site a events) (i : Fin 12) :
    let r := Reg.gpr (BitVec.ofNat 5 (18 + i.val))
    out.readReg64 r = s.readReg64 r :=
  (congrFun run.result.abi.nonvolatile ⟨i.val,by omega⟩).trans
    (entry_saved site c.image c.base (c.cpu s) i)

theorem Stable.returned (h : Stable p (c.cpu s)) (run : c.Call s out site a events) :
    Stable p (c.cpu out) := by
  obtain ⟨_,stack,live,_,rights⟩ := run.returned
  exact ⟨stack.trans h.stack,live,(kept_reg run 3).trans h.len,(kept_reg run 4).trans h.work,
    (kept_reg run 5).trans h.output,(kept_reg run 8).trans h.data,rights⟩

theorem call_header (h : Stable p (c.cpu s)) (site : HashSite) :
    Writes (c.cpu s).mem (site.entry c.image c.base (c.cpu s)).mem (addr p.work.base 344) 24 := by
  rw [(entry_fields site c.image c.base (c.cpu s)).1,
    (packet_memory (c.cpu s) site).1,h.work,Plan.buf,addr,BitVec.add_assoc]
  exact header_frame _ _ _

theorem hash_away (h : Stable p (c.cpu s)) (run : c.Call s out site a events)
    (r : Region) (stack : r.Disjoint (stackRegion p.sp 416))
    (digest : r.Disjoint (regionSlice p.work site.outOff 32)) :
    Same (site.entry c.image c.base (c.cpu s)).mem (c.cpu out).mem r := by
  let e := site.entry c.image c.base (c.cpu s)
  have sp : e.sp = p.sp := (site_regs _ _ _ _).1.trans h.stack
  have dst : e.readReg64 .x1 = addr p.work.base site.outOff :=
    (site_pointers c.image c.base site (w := p.work) h.work).2
  have st : callerStack e = stackRegion p.sp 416 := by
    unfold callerStack entryStack;rw [sp];rfl
  have toDest : callerOutput e = regionSlice p.work site.outOff 32 := by
    unfold callerOutput;rw [dst];rfl
  intro q hit
  apply run.result.frame
  · rw [st];exact fun g => stack q ⟨hit,g⟩
  · rw [toDest];exact fun g => digest q ⟨hit,g⟩

theorem call_away (h : Stable p (c.cpu s)) (run : c.Call s out site a events)
    (r : Region) (stack : r.Disjoint (stackRegion p.sp 416)) (work : r.Disjoint p.work) :
    Same (c.cpu s).mem (c.cpu out).mem r := by
  have cap := p.bound
  have bound := (out_position site).2.2
  have sub := regionSlice_inside p.work site.outOff 32 p.window.valid (by omega)
  exact ((call_header h site).apart p.window.valid (by omega) work).trans
    (hash_away h run r stack (fun q g => work q ⟨g.1,sub q g.2⟩))

theorem Published.hash (prev : Published p (c.cpu s).mem i) (h : Stable p (c.cpu s))
    (run : c.Call s out site a events) : Published p (c.cpu out).mem i :=
  prev.same (call_away h run p.uniform p.outputStack p.separate)

theorem call_slice (h : Stable p (c.cpu s)) (run : c.Call s out site a events)
    (off len : Nat) (fits : off+len ≤ 344)
    (away : off+len ≤ site.outOff ∨ site.outOff+32 ≤ off) :
    Same (c.cpu s).mem (c.cpu out).mem (regionSlice p.work off len) := by
  have cap := p.bound
  have valid := p.window.valid
  have sub := regionSlice_inside p.work off len valid (by omega)
  have bound := (out_position site).2.2
  have head := (call_header h site).within valid (by omega)
    (regionSlices_disjoint p.work off len 344 24 valid fits (by omega))
  refine head.trans (hash_away h run _ (fun q g => p.window.workStack q ⟨sub q g.1,g.2⟩) ?_)
  cases away with
  | inl h => exact regionSlices_disjoint _ _ _ _ _ valid h (by omega)
  | inr h =>
    have d := regionSlices_disjoint p.work site.outOff 32 off len valid h (by omega)
    exact fun q g => d q g.symm

theorem Material.block (prev : Material p (c.cpu s).mem) (h : Stable p (c.cpu s))
    (run : c.Call s out .block a events) : Material p (c.cpu out).mem := by
  have cap := p.bound
  have sz := p.seed_size
  have sf := p.suffix_size
  have keep := call_slice h run
  simp only [HashSite.outOff] at keep
  have valid := p.window.valid
  exact ⟨prev.seed.slice valid (by omega) (keep _ _ (by omega) (by omega)),
    prev.suffix.slice valid (by omega) (keep _ _ (by omega) (by omega)),
    (read_slice (i := 336) valid (by omega) (keep _ _ (by omega) (by omega))).trans prev.count⟩

#print axioms entry_saved
#print axioms kept_reg
#print axioms Stable.returned
#print axioms call_header
#print axioms hash_away
#print axioms call_away
#print axioms Published.hash
#print axioms call_slice
#print axioms Material.block

end Crypto.BlsXmd.ARM64
