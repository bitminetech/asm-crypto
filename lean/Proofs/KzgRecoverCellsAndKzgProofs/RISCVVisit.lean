import Proofs.KzgRecoverCellsAndKzgProofs.RISCVFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (BorrowScope Address Authority)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.BlsXmd.RISCV64 (Plain)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
variable {ctx : Context} {s t u w : CPU} {e f d : Log} {ops body : Events}
    {child : Extension ctx} {v : Input} {l : Layout} {ys : List CosetEvals} {ps : List KZGProof}

open Crypto.BlsClearCofactor.RISCV64 (Included)
variable {env : Ambient ctx.parent} {tick : Nat} {m n q : Machine} {x y z : CPU}
    {other : Ambient ctx.parent} {a b first second : CPU}
open Entrance.Blocks (Path)

structure Visit (ctx : Context) (child : Extension ctx) (env : Ambient ctx.parent)
    (tick : Nat) (m : Machine) (s x : CPU) (e : Log) (n : Machine) (t y : CPU) : Prop where
  path : Scheduled ctx child env tick m x e n y
  live : Live ctx.parent n t y
  system : SystemRegistersAgree m n
  access : Allowed ctx.parent e
  rights : Rights ctx t
  fixed : Crypto.BlsXmd.RISCV64.Plain s t

theorem Visit.append (a : Visit ctx child env tick m s x e n t y)
    (b : Visit ctx child env (tick + e.length) n t y f q u z) :
    Visit ctx child env tick m s x (e ++ f) q u z :=
  ⟨.append a.path b.path,b.live,a.system.trans b.system,
    fun op hit => (List.mem_append.mp hit).elim (a.access op) (b.access op),b.rights,a.fixed.trans b.fixed⟩

theorem Flow.visit (h : Flow ctx child s e t) (env : Ambient ctx.parent) (tick : Nat)
    (live : Live ctx.parent m s x) : ∃ n y, Visit ctx child env tick m s x e n t y := by
  obtain ⟨n,y,run,now,sys,access⟩ := h.run env tick live
  exact ⟨n,y,run,now,sys,access,h.next,h.fixed⟩

theorem Visit.follow (a : Visit ctx child env tick m s x e n t y) (b : Flow ctx child t f u) :
    ∃ d z, Visit ctx child env tick m s x (e ++ f) d u z := by
  obtain ⟨_,_,next⟩ := b.visit env (tick + e.length) a.live
  exact ⟨_,_,a.append next⟩

theorem Visit.nil (g : Rights ctx s) (live : Live ctx.parent m s x) :
    ∃ d z, Visit ctx child env tick m s x [] d s z :=
  (Flow.nil g).visit env tick live

#print axioms Visit.append
#print axioms Flow.visit
#print axioms Visit.follow
#print axioms Visit.nil

def Together (ctx : Context) (child : Extension ctx) (env other : Ambient ctx.parent)
    (tick : Nat) (m : Machine) (s x : CPU) (n : Machine) (t y : CPU) (e : Log) (u w : CPU) :=
  ∃ f a j b, Visit ctx child env tick m s x e f u a ∧ Visit ctx child other tick n t y e j w b

theorem Together.finish (run : Together ctx child env other tick m s x n t y e u w)
    (left : Path ctx.place u ops a) (right : Path ctx.place w ops b) :
    Together ctx child env other tick m s x n t y (e ++ nativeEvents ops) a b := by
  obtain ⟨_,_,_,_,l,r⟩ := run
  obtain ⟨_,_,one⟩ := l.follow (.wrapper l.rights left)
  obtain ⟨_,_,two⟩ := r.follow (.wrapper r.rights right)
  exact ⟨_,_,_,_,one,two⟩

theorem Together.append {i j : Machine}
    (l : Visit ctx child env tick m s x e i u a) (r : Visit ctx child other tick n t y e j w b)
    (tail : Together ctx child env other (tick + e.length) i u a j w b f first second) :
    Together ctx child env other tick m s x n t y (e ++ f) first second := by
  obtain ⟨_,_,_,_,one,two⟩ := tail
  exact ⟨_,_,_,_,l.append one,r.append two⟩

theorem Together.start (env other : Ambient ctx.parent) (tick : Nat)
    (l : Rights ctx s) (r : Rights ctx t) (lx : Live ctx.parent m s x) (ly : Live ctx.parent n t y) :
    Together ctx child env other tick m s x n t y [] s t := by
  obtain ⟨_,_,one⟩ := (Flow.nil (child := child) l).visit env tick lx
  obtain ⟨_,_,two⟩ := (Flow.nil (child := child) r).visit other tick ly
  exact ⟨_,_,_,_,one,two⟩

#print axioms Together.finish
#print axioms Together.append
#print axioms Together.start
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
