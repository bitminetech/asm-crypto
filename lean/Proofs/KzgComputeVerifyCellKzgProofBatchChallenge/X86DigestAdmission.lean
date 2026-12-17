import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Validator
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read)

variable {s v u : Cpu} {b : Buffers} {q : Request} {fixed : Region → Prop} {base : Address}
  {es : Array CellChallenge.Entry}
open Crypto.Kzg.CellChallenge.X86_64
open Crypto.Kzg.CellChallenge.X86_64.Guard
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
variable {auth : Authority}

theorem AccessRights.word {stk : Region} (h : AccessRights b stk fixed auth) {r : Region}
    (valid : r.Valid) (held : ∀ p, r.Contains p → (ownership b stk fixed).protected p)
    (off : Nat) (fits : off + 8 ≤ r.bytes) :
    Read auth (r.base + BitVec.ofNat 64 off) := by
  intro p hit
  obtain ⟨j,lt,rfl⟩ := hit
  change j < 8 at lt
  apply h.read
  apply held
  change r.Contains (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by omega)

theorem Launch.transcript (h : Launch s v u .hash base) (a : EntryData s b q fixed)
    (data : Transcript.Loaded b q es (byteView v.mem) (v.regs.get .rdi) (v.regs.get .rsi) (v.regs.get .rdx)) :
    Transcript.Loaded b q es (byteView u.mem) (u.regs.get .rdi) (u.regs.get .rsi) (u.regs.get .rdx) := by
  rw [h.first,h.second,h.third]
  apply data.transport (h.stable a data.ready)
  obtain ⟨_,_,sub⟩ := data.ready.slices (r := b.workHead q.m)
    (List.mem_append_left _ (by simp [Buffers.localReads]))
  exact h.away (fun p hit => a.regions.stackStorage p ⟨h.frame.held p hit.1,sub p hit.2⟩)

theorem Launch.digest (h : Launch s v u .hash base) (a : EntryData s b q fixed)
    (data : Transcript.Loaded b q es (byteView v.mem) (v.regs.get .rdi) (v.regs.get .rsi) (v.regs.get .rdx))
    (align : (CallSite.hash.target base).toNat % 16 = 0)
    (ret : canonical (CallSite.hash.link base) = true)
    (live : v.ms = none) (df : u.flags.df = false)
    (target : canonical (CallSite.hash.target base + 64#64) = true)
    (code : loaded prefixBytes (CallSite.hash.target base) u)
    (text : CodeAuthority prefixBytes (CallSite.hash.target base) auth)
    (rights : AccessRights b (stack s) fixed auth) :
    HashEntry b q es (CallSite.hash.target base) auth u := by
  have d := h.transcript a data
  obtain ⟨valid,aligned,inside⟩ := d.ready.slices (r := b.request)
    (List.mem_append_left _ (by simp [Buffers.localReads]))
  obtain ⟨val,al,sub⟩ := d.ready.slices (r := b.workHead q.m)
    (List.mem_append_left _ (by simp [Buffers.localReads]))
  refine ⟨d,h.pc,align,Nat.le_trans (by decide) h.frame.room,h.frame.align,by rw [h.link];exact ret,
    h.live.trans live,by rw [h.pc];exact target,df,code,text,?_,?_,?_,?_⟩
  · rw [d.requestPtr]
    simpa using rights.word valid (fun p hp => .inr (.inr (.inl (inside p hp)))) 0 (by change _ ≤ 56;decide)
  · rw [d.requestPtr]
    exact rights.word valid (fun p hp => .inr (.inr (.inl (inside p hp)))) 16 (by change _ ≤ 56;decide)
  · rw [d.scratchPtr]
    simpa using rights.word val (fun p hp => .inr (.inr (.inl (sub p hp)))) 0 (by change _ ≤ 8;decide)
  · change Read auth (linkSlot u).base
    simpa using rights.word h.frame.link (fun p hp => .inr (.inl (h.frame.held p hp))) 0
      (by change _ ≤ 8;decide)

#print axioms Launch.digest
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
