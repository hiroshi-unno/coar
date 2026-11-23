; ModuleID = 'starvation_spin_runs_forever.c'
source_filename = "starvation_spin_runs_forever.c"
target datalayout = "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i128:128-f64:32:64-f80:32-n8:16:32-S128"
target triple = "i386-pc-linux-gnu"

@x = dso_local global i32 0, align 4, !dbg !0

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @wait1(ptr noundef %0) #0 !dbg !15 {
  %2 = alloca ptr, align 4
  store ptr %0, ptr %2, align 4
    #dbg_declare(ptr %2, !20, !DIExpression(), !21)
  br label %3, !dbg !22

3:                                                ; preds = %6, %1
  %4 = load i32, ptr @x, align 4, !dbg !23
  %5 = icmp ne i32 %4, 1, !dbg !24
  br i1 %5, label %6, label %7, !dbg !22

6:                                                ; preds = %3
  br label %3, !dbg !22, !llvm.loop !25

7:                                                ; preds = %3
  ret ptr null, !dbg !27
}

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @set1(ptr noundef %0) #0 !dbg !28 {
  %2 = alloca ptr, align 4
  store ptr %0, ptr %2, align 4
    #dbg_declare(ptr %2, !29, !DIExpression(), !30)
  store i32 1, ptr @x, align 4, !dbg !31
  ret ptr null, !dbg !32
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !33 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !36, !DIExpression(), !40)
    #dbg_declare(ptr %3, !41, !DIExpression(), !42)
  %4 = call i32 @pthread_create(ptr noundef %2, ptr noundef null, ptr noundef @wait1, ptr noundef null) #3, !dbg !43
  %5 = call i32 @pthread_create(ptr noundef %3, ptr noundef null, ptr noundef @set1, ptr noundef null) #3, !dbg !44
  %6 = load i32, ptr %2, align 4, !dbg !45
  %7 = call i32 @pthread_join(i32 noundef %6, ptr noundef null), !dbg !46
  %8 = load i32, ptr %3, align 4, !dbg !47
  %9 = call i32 @pthread_join(i32 noundef %8, ptr noundef null), !dbg !48
  ret i32 0, !dbg !49
}

; Function Attrs: nounwind
declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

declare i32 @pthread_join(i32 noundef, ptr noundef) #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #1 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!6, !7, !8, !9, !10, !11, !12, !13}
!llvm.ident = !{!14}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "x", scope: !2, file: !3, line: 6, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "starvation_spin_runs_forever.c", directory: "/w/benchmarks/C/concurrency", checksumkind: CSK_MD5, checksum: "33ca8375cfe66cb32035f91ec8edde7d")
!4 = !{!0}
!5 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!6 = !{i32 1, !"NumRegisterParameters", i32 0}
!7 = !{i32 7, !"Dwarf Version", i32 5}
!8 = !{i32 2, !"Debug Info Version", i32 3}
!9 = !{i32 1, !"wchar_size", i32 4}
!10 = !{i32 8, !"PIC Level", i32 2}
!11 = !{i32 7, !"PIE Level", i32 2}
!12 = !{i32 7, !"uwtable", i32 2}
!13 = !{i32 7, !"frame-pointer", i32 2}
!14 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!15 = distinct !DISubprogram(name: "wait1", scope: !3, file: !3, line: 7, type: !16, scopeLine: 7, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!16 = !DISubroutineType(types: !17)
!17 = !{!18, !18}
!18 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 32)
!19 = !{}
!20 = !DILocalVariable(name: "a", arg: 1, scope: !15, file: !3, line: 7, type: !18)
!21 = !DILocation(line: 7, column: 19, scope: !15)
!22 = !DILocation(line: 8, column: 3, scope: !15)
!23 = !DILocation(line: 8, column: 10, scope: !15)
!24 = !DILocation(line: 8, column: 12, scope: !15)
!25 = distinct !{!25, !22, !26}
!26 = !DILocation(line: 9, column: 3, scope: !15)
!27 = !DILocation(line: 10, column: 3, scope: !15)
!28 = distinct !DISubprogram(name: "set1", scope: !3, file: !3, line: 12, type: !16, scopeLine: 12, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!29 = !DILocalVariable(name: "a", arg: 1, scope: !28, file: !3, line: 12, type: !18)
!30 = !DILocation(line: 12, column: 18, scope: !28)
!31 = !DILocation(line: 13, column: 5, scope: !28)
!32 = !DILocation(line: 14, column: 3, scope: !28)
!33 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 16, type: !34, scopeLine: 16, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!34 = !DISubroutineType(types: !35)
!35 = !{!5}
!36 = !DILocalVariable(name: "t1", scope: !33, file: !3, line: 17, type: !37)
!37 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_t", file: !38, line: 27, baseType: !39)
!38 = !DIFile(filename: "/usr/include/bits/pthreadtypes.h", directory: "", checksumkind: CSK_MD5, checksum: "8a5acdbeec491eca11cf81cb1ef77ea7")
!39 = !DIBasicType(name: "unsigned long", size: 32, encoding: DW_ATE_unsigned)
!40 = !DILocation(line: 17, column: 13, scope: !33)
!41 = !DILocalVariable(name: "t2", scope: !33, file: !3, line: 17, type: !37)
!42 = !DILocation(line: 17, column: 17, scope: !33)
!43 = !DILocation(line: 18, column: 3, scope: !33)
!44 = !DILocation(line: 19, column: 3, scope: !33)
!45 = !DILocation(line: 20, column: 16, scope: !33)
!46 = !DILocation(line: 20, column: 3, scope: !33)
!47 = !DILocation(line: 21, column: 16, scope: !33)
!48 = !DILocation(line: 21, column: 3, scope: !33)
!49 = !DILocation(line: 22, column: 3, scope: !33)
