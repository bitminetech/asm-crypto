import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.HashData
import Proofs.KzgCellChallenge.X86Equal

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open Crypto.X86_64 (byteView)
open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.Kzg.CellChallenge (Geometry scratchBytes)
open Crypto.Kzg.CellChallenge.X86_64
open Crypto.Kzg.CellChallenge.X86_64.Guard
open X86 (canonical)
open Crypto.X86_64 (byteView_read64)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

structure HashEntry (b : Buffers) (q : Request) (es : Array CellChallenge.Entry)
    (base : Address) (auth : Authority) (s : X86.Cpu) : Prop where
  data : Transcript.Loaded b q es (byteView s.mem) (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx)
  pc : s.rip = base
  align : base.toNat % 16 = 0
  room : 568 ≤ (s.regs.get .rsp).toNat
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  link : X86.canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  live : s.ms = none
  target : canonical (s.rip + 64#64) = true
  direction : s.flags.df = false
  code : loaded prefixBytes base s
  text : CodeAuthority prefixBytes base auth
  commitments : Read auth (s.regs.get .rdi)
  entries : Read auth (s.regs.get .rdi + 16#64)
  capacity : Read auth (s.regs.get .rsi)
  linkage : Read auth (s.regs.get .rsp)

namespace HashEntry
variable {b : Buffers} {q : Request} {es : Array CellChallenge.Entry}
    {base : Address} {auth : Authority} {s : X86.Cpu}
    (a : HashEntry b q es base auth s)

def entry : Crypto.Kzg.CellChallenge.X86_64.Guard.Entry base where
  cpu := s
  args := ⟨q.commitments,es⟩
  request := b.layout q.m es.size
  requestAddress := a.data.requestPtr
  encoded := a.data.encoded
  bounded := a.data.bounded
  extent := scratchBytes q.m es.size
  accessible := a.data.fit.1
  header := a.data.fit.2
  headerValue := by rw [byteView_read64];exact a.data.count
  pc := a.pc
  stackAligned := a.stackAligned
  aligned := a.align
  returnCanonical := a.link
  authority := auth
  target := a.target
  direction := a.direction
  live := a.live
  text := a.text
  commitments := a.commitments
  entries := a.entries
  capacity := a.capacity
  linkage := a.linkage
  code := a.code

theorem sufficient : a.entry.need ≤ a.entry.extent := Nat.le_refl _

theorem same {u : X86.Cpu} {rights : Authority}
    (d : HashEntry b q es base rights u)
    (sp : s.regs.get .rsp = u.regs.get .rsp) (link : s.mem.readSize .q (s.regs.get .rsp) = u.mem.readSize .q (u.regs.get .rsp)) :
    Crypto.Kzg.CellChallenge.X86_64.Guard.Public a.entry d.entry :=
  ⟨a.data.resultPtr.trans d.data.resultPtr.symm,rfl,
    a.data.scratchPtr.trans d.data.scratchPtr.symm,rfl,sp,link,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {stack : Region} {fixed : Region → Prop} {image : Image}
    (child : Nested b q stack fixed (frame s) (entryRegions image base s))

include child

theorem geometry (space : Allocation b q stack fixed) :
    Geometry a.entry.args a.entry.request (entryRegions image base s) (s.regs.get .rdx) (s.regs.get .rsi + 8#64) (frame s) :=
  a.data.geometry space child

theorem grants : Delegated (ownership b stack fixed) (entryScope image base (a.entry)) :=
  a.data.grants child

#print axioms entry
#print axioms sufficient
#print axioms same
#print axioms geometry
#print axioms grants
end HashEntry
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
